# Track the explicit surface fragment separately from the core corpus.
set -euo pipefail
ulimit -c 0
root=upstream/antt/fixtures/surface
printf 'path\tkind\tline\trule\tdeclaration\tdiagnostic\n' > surface-diagnostics.tsv
printf 'path\tsuite\texpectation\tnormal_form\tprobe\trule\n' > surface.tsv
while IFS= read -r -d '' path; do
    rel=${path#"$root/"}
    suite=${rel%%/*}
    if [[ -L $path ]]; then
        printf '%s\t%s\tunspecified\tunknown\tsymlink\t-\n' "$path" "$suite" >> surface.tsv
        continue
    fi
    rule=-
    expectation=unspecified
    header=
    IFS= read -r header < "$path" || :
    if [[ $header == '-- expect: '* ]]; then
        expectation=${header#'-- expect: '}
        expectation=${expectation%%[[:space:]]*}
    fi
    nf=no
    if [[ -f ${path%.antt}.nf ]]; then nf=yes; fi
    probe=unprobed
    if [[ $suite == reject || ( $suite == accept && ( $expectation == accept || $expectation == accept-with-axioms ) ) ]]; then
        opts=()
        if [[ $suite == reject || $expectation == accept-with-axioms ]]; then opts+=(--allow-axioms); fi
        rc=0
        output=$(timeout 3 ./cedar --diagnostic-tsv --surface "${opts[@]}" < "$path" 2>&1) || rc=$?
        case $rc in
            0) if [[ $suite == reject ]]; then probe=negative-accepted
               elif [[ $output == *'Conditional on '* ]]; then probe=conditional-core
               else probe=closed-core; fi ;;
            1) while IFS=$'\t' read -r marker kind line rule_name decl; do
                   if [[ $marker == @cedar ]]; then rule=$rule_name; break; fi
               done <<< "$output"
               if [[ $rule == - ]]; then echo "Missing diagnostic for $path" >&2; exit 1; fi
               # Universe bounds are language rules. Only legacy errors lack a typed category.
               message=${output##*$'\n'}
               if [[ $kind == ResourceLimit || ( $kind == Unclassified &&
                   ( $message == *' limit ['* || $message == *'arena exhausted ['* ) ) ]]; then
                   probe=resource-limit
               elif [[ $suite == reject ]]; then
                   probe=negative-refusal
                   if [[ $kind != Unclassified && ( $header == "-- expect: reject [$kind]" ||
                       ( -n $decl && $header == "-- expect: reject [$kind] $decl" ) ) ]]; then
                       probe=negative-match
                   fi
               else probe=core-refusal; fi
               printf '%s\t%s\t%s\t%s\t%s\t%s\n' "$path" "$kind" "$line" "$rule" "$decl" "${output##*$'\n'}" >> surface-diagnostics.tsv ;;
            124) probe=timeout ;;
            *) echo "Abnormal exit $rc in surface probe $path" >&2; exit 1 ;;
        esac
    fi
    if [[ $probe == closed-core && $nf == yes ]]; then
        target=$(sed -n 's/^-- nf: //p' "$path")
        if [[ -z $target ]]; then nf=missing-target
        else
            rc=0
            timeout 5 ./cedar --surface --nf "$target" < "$path" >actual.nf || rc=$?
            case $rc in
                0) if diff -q <(sed 's/[[:space:]]*$//' "${path%.antt}.nf") actual.nf >/dev/null; then nf=match
                   else
                       nf=mismatch
                       echo "Surface normal mismatch $path"
                       head -c 512 actual.nf
                       echo
                   fi ;;
                1) nf=unsupported ;;
                124) nf=timeout ;;
                *) echo "Abnormal normalization exit $rc on $path" >&2; exit 1 ;;
            esac
        fi
    fi
    printf '%s\t%s\t%s\t%s\t%s\t%s\n' "$path" "$suite" "$expectation" "$nf" "$probe" "$rule" >> surface.tsv
done < <(find "$root" \( -type f -o -type l \) -name '*.antt' -print0 | LC_ALL=C sort -z)
awk -F '\t' '
    NR==1 {next}
    NF!=6 || seen[$1]++ || $4=="timeout" || $4=="mismatch" {exit 1}
    $5=="resource-limit" {print "Surface resource regression",$1; exit 1}
    {suite[$2]++; result[$5]++}
    END {
        for(k in result) print "Surface probe",k,result[k]
        if(result["negative-accepted"] || result["timeout"] || result["symlink"]!=16 || NR!=2075 || suite["accept"]!=957 || suite["reject"]!=708 ||
           suite["libraries"]!=355 || suite["report"]!=54) exit 1
    }
' surface.tsv
# Pin each successful check and any associated normal form independently.
while read -r source normal; do
    awk -F '\t' -v path="$root/accept/$source" -v normal="$normal" '
        $1==path && $4==normal && $5=="closed-core" {found=1}
        END {if(!found) {print "Surface regression",path; exit 1}}
    ' surface.tsv
done <<'BASELINE'
clauses/Plus.antt match
cubical/AProofSortIsTheValueOfAnImplicitFamilyTwin.antt no
cubical/APartialFunctionGivenWhereAFunctionFromAnImplicitTypeIsWanted.antt no
cubical/ALineSolvesAnImplicitTypeInALetTwin.antt no
cubical/TheIntervalSolvesTheDomainOfAnArgumentsTypeTwin.antt no
clauses/ParametrizedFunctionSharesItsEliminator.antt match
opaque/ASymbolAndAFaceInOneTelescope.antt no
opaque/AWhereFunctionNamedUnfolding.antt no
cubical/ALineSolvesAnImplicitTypeAtAWrittenLevelTwin.antt no
cubical/CoeAtALineTwin.antt no
cubical/ComponentOfAProductIsALineTwin.antt no
cubical/ExtFamilyIsALineTwin.antt no
cubical/HcomAtALineTwin.antt no
cubical/SubtypeBaseIsALineTwin.antt no
cubical/TypeArgumentIsALineTwin.antt no
hits/DeadTubeInAFacesArgument.antt no
opaque/AnOpaqueLine.antt no
opaque/InsideAModuleBlock.antt no
opaque/ALineForAModuleBlock.antt no
records/FieldIsALineTwin.antt no
signatures/ParameterIsALineTwin.antt no
core/AFieldsTypeNamesSomeEarlierFields.antt no
core/WhereIsANameInMarks.antt no
core/AnOperatorThatTwoTypesShareFirst.antt no
core/AnOperatorThatTwoTypesShareSecond.antt no
core/AnUnderscoreInANameMarksNothing.antt match
core/ALevelsSolutionRenewsTheBudgetOfAttempts.antt no
core/ASolutionRenewsTheBudgetOfAttempts.antt no
core/ImplicitSolvedBeforeItsLevel.antt match
core/ImplicitsAliasedBeforeSolved.antt match
core/ImplicitsInferred.antt match
core/WhetherAVariableIsATypeWaits.antt no
core/LevelAtTheBound.antt no
core/SharedRowsUnderFailedAttempts.antt no
core/SolvedLevel.antt no
cubical/ABlankAfterASilentProofIsTheNextArgument.antt no
cubical/ABlankInAComsLineIsOneBlankTwin.antt no
cubical/AMovedLineUnderTheTubesFace.antt no
cubical/CopyUnderAFaceFarDown.antt no
cubical/DeadCodomain.antt no
cubical/PathLibrary.antt match
cubical/DeadSystemWithFaces.antt no
cubical/FacesOfAClosedSystemAreComparedWhereNothingIsBound.antt no
cubical/SystemAtACodomainThatSplitsOnItsFace.antt no
cubical/TheIntervalSolvesAnImplicitTypeTwin.antt no
cubical/TheNormalFormOfAnAbstractDefinitionFiresFaces.antt match
hits/AnEmptySystemInAFacesArgument.antt no
cubical/ATypeWhoseFacesWaitIsRefusedTwin.antt no
hits/AFacesArgumentIsTypedUnderTheFace.antt no
hits/AnEmptySystemInACoeLinesIndex.antt no
hits/CompositeFaceNested.antt match
hits/DeadTubeInACoeLinesIndex.antt no
hits/FcoeInFace.antt match
signatures/BlockParameterIsALineTwin.antt no
signatures/ModuleTelescopeShadowed.antt no
signatures/ConstructorFieldIsALineTwin.antt no
hits/ATubeDeadInOneBranchOfADisjunction.antt no
hits/DeadTubeInEveryBranchOfADisjunction.antt no
hits/GlobularTorus.antt match
hits/MutualCompositeFace.antt match
hits/InfinitaryFace.antt match
opaque/ANameThatUnfoldsEverywhereIsIdleOnALine.antt no
opaque/ANormalFormUnfoldsWhatIsAbstract.antt match
opaque/AnOpaqueDefinitionAndALemmaThatUnfoldsIt.antt no
opaque/UnfoldingIsTransitive.antt no
signatures/Parametrized.antt match
clauses/NestedSharedLets.antt no
core/AFilesOwnPathHidesThePreludes.antt no
core/AuxiliaryDefinitionsUnderAnUnnamedComponent.antt no
core/PrimPath.antt no
core/TwoEqualChainsOfSixteenArrows.antt no
cubical/DimensionLetBoundTwin.antt no
opaque/ASharedSolutionGoesAlongWithAClausesQuestionUnderALine.antt no
opaque/ASharedSolutionNeedsASymbolThatItsTelescopeLeavesOut.antt no
records/Tuples.antt match
clauses/RecursiveCallVariesADimensionAtAHigherInductiveMatchTwin.antt no
clauses/ACallInsideACallsArgumentNamesTheScrutineeWhereItsOwnHypothesisKeepsIt.antt no
clauses/ACallNamesTheScrutineeOfAnElimThatIsEnteredOnce.antt no
clauses/ACaseLeavesTwoFieldsBlankAndNamesTheirHypotheses.antt no
clauses/BlockOfAOneClauseFunction.antt no
clauses/ElimAs.antt match
clauses/ElimInClause.antt match
clauses/ElimLambdaTwin.antt match
clauses/ElimScrutinee.antt match
clauses/ElimWithAMotiveForEachSortTakesTheCasesThatItsRefusalLists.antt no
clauses/EmptyCaseTwin.antt no
clauses/FlatElimOnAMutualSortWithAPathConstructor.antt no
clauses/FlatElimOnAWideMutualSignature.antt no
clauses/InferredIndexSolvedByARecursiveCall.antt no
clauses/PolymorphicFunctionSharesItsEliminatorAtInferredArguments.antt no
cubical/ElimIntoALineTwin.antt no
hits/IndexedRecursivePathCaseAtAVariableIndexTwin.antt no
hits/IndexedRecursivePathCaseByAWrittenMotive.antt no
clauses/Leq.antt match
clauses/NestedPattern.antt match
clauses/SecondColumnFirst.antt match
clauses/SharedLetsBeneathAPathCase.antt no
hits/AccumulatorBeneathPendingCube.antt match
hits/NestedPendingCubesWithFaces.antt match
hits/OuterHypothesisInCubeFaces.antt match
hits/UniformSiblingsLeafCountsForTheOuterMatch.antt match
clauses/CourseOfValuesSiblingNeutral.antt match
clauses/CourseOfValuesSiblingSplit.antt match
clauses/CourseOfValuesUnderCube.antt no
clauses/ALocalElimOnTheValueOfARecursiveCall.antt no
clauses/AMatchBesideAPathConstructorOfAnotherTypeOfTheBlock.antt no
clauses/CourseOfValues.antt match
clauses/ElimCaseUsesAHypothesisWhereAParameterAtAOneElementTypeNamesTheIndex.antt no
clauses/ElimCaseUsesAHypothesisWhereAParameterOnlyNamesTheIndex.antt no
clauses/ElimNamesAHypothesisAtTheSameIndexThatIsNoVariable.antt no
clauses/FlatElimOnAMutualFamilyAtAnIndexThatIsNoConstructorForm.antt no
clauses/HitIndexNoConflictTwin.antt match
clauses/Map.antt match
clauses/StuckIndexEquation.antt match
core/MismatchTooLargeToPrintTwin.antt no
core/Naturals.antt match
hits/IndexedRecursivePathCaseAtAVariableIndex.antt no
signatures/IndexedFamilies.antt match
signatures/MutualData.antt match
signatures/RoseAsAMutualFamily.antt match
clauses/ACallWritesAVariableWhereAnEarlierPatternHasAConstructor.antt no
clauses/AVariableWhereAKeptPatternHasAConstructorWithAFieldThatIsTaken.antt no
clauses/CostlyCallBeneathIndexEquations.antt no
clauses/SiblingFieldRecursive.antt no
hits/InfinitaryHypothesisBeneathCube.antt match
clauses/ACallMayDifferAtAComponentThatTheHypothesisTakes.antt no
clauses/CourseOfValuesTupleComponent.antt no
clauses/CourseOfValuesTupleSubWrittenWhole.antt no
clauses/TheCaseFormInATuplesComponentThatTheHypothesisTakes.antt no
clauses/TupleConfirmSharing.antt no
clauses/ABlankOfARecursiveCallDiffersFromWhatTheHypothesisKeeps.antt no
clauses/ACallsEarlierArgumentDependsOnAFieldOfALaterOneThroughAnIndexTwin.antt no
clauses/ACallsEarlierArgumentDependsOnALaterOneThroughAnEquation.antt no
clauses/ACallsEarlierArgumentDependsOnALaterOneThroughAnEquationTwin.antt no
clauses/CourseOfValuesSibling.antt match
clauses/SiblingFieldsBeneathHit.antt match
hits/ARecursionVariableWhoseTypeIsStuckAtTheRootTwin.antt match
hits/MatchStylesBeneathPendingCube.antt match
hits/PointOrderMovesADependentParameter.antt match
hits/UniformSiblingsLeafAboveAComponent.antt match
BASELINE
# Require the axiom policy and conditional verdict together.
for source in TheEscapedWordIsAName AnAxiomAtTwoLevels AnAxiomOnAnUnfoldingLineIsIdle \
    APathTypedAxiom AnAxiomInAModuleBlock AnAxiomIsARigidHead AnAxiomsTypeRestsOnAnother \
    RecordsAndDataOverAnAxiom RestsOnAnAxiomAtSeveralRemoves; do
    awk -F '\t' -v path="$root/accept/axioms/$source.antt" '
        $1==path && $3=="accept-with-axioms" && $5=="conditional-core" {found=1}
        END {if(!found) {print "Surface assumption regression",path; exit 1}}
    ' surface.tsv
done
while read -r source; do
    awk -F '\t' -v path="$root/reject/$source" '
        $1==path && $5=="negative-match" {found=1}
        END {if(!found) {print "Surface diagnostic regression",path; exit 1}}
    ' surface.tsv
done <<'REJECTIONS'
axioms/AnAxiomAtALine.antt
core/ACaseThatHandsBackAFieldForcesNothing.antt
core/AnEliminatorIntoATypeWithOneElementForcesNothing.antt
core/AnotherTypesConstructorLetThroughOnABlankHasNoCase.antt
core/AnotherTypesConstructorLetThroughOnABlankMeetsAnEliminator.antt
hits/CornersDisagree.antt
hits/PathConstructorFaceArity.antt
holes/AnUndeterminedImplicitIsNeverAdmitted.antt
signatures/DataAtTheLargestWrittenLevel.antt
signatures/MutualFieldTargetLevels.antt
axioms/ABlocksDimensionLeadsAnAxiomsType.antt
core/ALambdaOverADimensionStatesNoType.antt
records/EmptyRecordWithNothingExpected.antt
records/RecordValueWithNothingExpected.antt
core/AnEliminatorOfAHigherTypeIsNotInverted.antt
clauses/ACallDependsOnAModulesParameterThatAnElimTakesApart.antt
clauses/ACallNamesTheScrutineeInACaseBesideOneThatNamesItsHypothesis.antt
clauses/ACallNamesTheScrutineeOfAnElimThatIsEnteredAgain.antt
clauses/ACallOfAWhereBoundFunctionUnderAnElimOnItsClausesVariable.antt
clauses/ANamedHypothesisWhoseImplicitArgumentOnlyAProductsFieldsTell.antt
clauses/ElimScrutineeInCase.antt
clauses/TheScrutineeOfAnInnerElimInAnArgumentThatTheHypothesisTakes.antt
core/ACaseThatPassesAFieldOnForcesNothing.antt
cubical/ComTubesDisagreeAsWritten.antt
cubical/FacesThatHoldThroughoutDisagree.antt
cubical/SystemFacesDisagree.antt
axioms/ABlankUnderAnAxiomIsNotDetermined.antt
axioms/AnAxiomDoesNotCompute.antt
axioms/TwoAxiomsOfOneTypeAreApart.antt
axioms/TwoCallsOfAnAxiomAtOtherArguments.antt
clauses/ABlankOfARecursiveCallIsAVariableThatThePatternLeavesUnnamed.antt
clauses/CallInfersAnotherLeadingArgument.antt
clauses/ElimMissingCase.antt
clauses/ElimWithAMotiveForEachSortGivesEachHypothesisItsOwnSortsMotive.antt
clauses/ElimWithAMotiveForEachSortInAnotherUniverse.antt
clauses/ElimWithAMotiveForEachSortInAnotherUniverseAtALevelParameter.antt
clauses/ElimWithAMotiveForEachSortLacksACaseOfTheOtherSort.antt
clauses/ElimWithAMotiveForEachSortListsItsMissingCasesToBePasted.antt
clauses/ElimWithAMotiveForEachSortMissesTheBoundaryOfAPathConstructorOfTheOtherSort.antt
clauses/ElimWithAMotiveOfAnotherSortsTypeInTheSecondPlace.antt
clauses/ElimWithItsTwoMotivesExchanged.antt
clauses/ElimWithItsTwoMotivesThatReadTheirValuesExchanged.antt
clauses/EmptyCase.antt
clauses/NotStructuralSwapped.antt
clauses/SignatureNameNotInScope.antt
clauses/WhereLaterHelperNotInScope.antt
clauses/WhereOuterNotInScope.antt
core/ABlankBehindAPlaceThatWaitsAtATypeWithOneElement.antt
core/ABlankThatALaterArgumentDecidesUnderATypeByCases.antt
core/ABlankThatOnlyAConstructorsLaterIndexDecides.antt
core/AComparisonThatBeginsAgainStillFindsTheMismatch.antt
core/AMismatchBeneathTwentyWrittenChoicesIsTold.antt
core/APreludeNameAboveTheFilesOwn.antt
core/ASecondBlankAtAFieldIsNotOpened.antt
core/ATermThatWaitsForItself.antt
core/ATermWaitsForItsType.antt
core/AnIllTypedTermLetThroughOnABlankIsComputedWith.antt
core/AnOpenMetavariableOfAnotherUniverseIsNoSolution.antt
core/AxiomNotImported.antt
core/DataThatACallDropsIsNotTheArgumentBesideIt.antt
core/DoNestedActionNeedsTheNameItStandsFor.antt
core/ImplicitAfterProofInserted.antt
core/NotInScope.antt
core/TupleAgainstATypeComputedFromABlank.antt
core/TwoProjectionsInTwoSpinesAreNotEqualByCongruence.antt
core/TypeMismatch.antt
core/UnderscoresInAPrefixUseNameNoOperator.antt
cubical/ABlankInAComsLineIsOneBlank.antt
cubical/ABlankThatOnlyACompositionsOwnFaceDecides.antt
cubical/ABlankThatOnlyTheOuterBoundaryOfACubeInACubeDecides.antt
cubical/ALineMadeFromAPathSolvesAnImplicitType.antt
cubical/BranchesOfADisjunctiveFaceDisagree.antt
cubical/DeadComponentNamesNothingInScope.antt
cubical/ExtBodyOffDiagonal.antt
cubical/ExtFacesDisagreeInASignature.antt
cubical/ExtTooFewBinders.antt
cubical/LineIsNotCube.antt
cubical/LinesAreTheValuesOfAnImplicitFamilyAtAWrittenLevel.antt
cubical/PartsOfAPartialElementDisagree.antt
cubical/TubeOffCap.antt
cubical/TubesDisagree.antt
cubical/VTypeWrongLevel.antt
cubical/WrongEndpoint.antt
hits/ElimBoundaryMismatch.antt
hits/EmptyOwedArgumentBeneathPendingCube.antt
holes/ASignatureWhoseFacesDisagreeIsNotAssumed.antt
opaque/ReflAtAnOpaqueDefinitionWithoutTheClause.antt
opaque/WhatUnfoldsAnOpaqueDefinitionIsSealedWithIt.antt
records/ABlankThatALaterArgumentDecidesUnderARecordTypeByCases.antt
records/RecordValueWhereAUniverseIsExpected.antt
signatures/AConstructorStatesItsOwnTypeInADeclaredTypeAndItsBlanksStayOpen.antt
clauses/ACallThatChangesARecursiveFieldDoesNotKeepIt.antt
clauses/ACatchAllDoesNotComputeAtAVariable.antt
clauses/CourseOfValuesHIT.antt
clauses/MissingCases.antt
clauses/TheScrutineeInAFieldThatTheHypothesisTakes.antt
clauses/WrittenDischargeNamesInhabitedBinder.antt
hits/APathCaseUnderAnotherCubeWaitsForItsOwnBoundary.antt
clauses/CourseOfValuesBeneathLaterCube.antt
core/ABlankUnderCasesIsSplitOnceBesideAnOpenLet.antt
core/ACaseInsideACaseGivesTheOtherSide.antt
clauses/ALaterArgumentLiesOverTheMatchedValue.antt
clauses/AReflexiveIndexEquationIsLeftStanding.antt
clauses/AnElimReadsItsScrutineesTypeAndItsGoalUpToConversion.antt
clauses/AnElimWhoseGoalMustFollowItsScrutinee.antt
clauses/BlankOnlyTheCallsResolutionFills.antt
clauses/KByAMatchOnRefl.antt
clauses/UipByAMatchOnRefl.antt
clauses/UipThroughAFamilyThatRepeatsItsParameter.antt
core/AShortConstructorLeavesNoLaterImplicitFieldToABlank.antt
core/AnEliminatorOfAnIndexedTypeIsNotInverted.antt
core/MismatchTooLargeToPrint.antt
clauses/ARefusalShowsARecursiveCallAsItIsWritten.antt
clauses/ATypeErrorBesideAHelperThatNeedsTheSecondOrderIsWhatIsTold.antt
clauses/ElimNamesAHypothesisAtAnIndexThatIsNoVariable.antt
clauses/SiblingFieldBeneathHit.antt
clauses/ACallInATypeThatAMotiveAbstractsDoesNotDescend.antt
clauses/InfinitaryRewrapped.antt
clauses/NotStructural.antt
clauses/WhereNotStructural.antt
clauses/CourseOfValuesTupleSub.antt
clauses/TheScrutineeInAComponentOfATupleBesideTheMatchedArgument.antt
clauses/TheScrutineeInATupleThatWaitsInACallsArgument.antt
clauses/TheScrutineeInATuplesComponentThatTheHypothesisTakes.antt
clauses/TheScrutineeOfAnInnerElimInATuplesComponentThatTheHypothesisTakes.antt
clauses/ABlankWhoseShapeAnInstanceCanMoveIsNotRead.antt
clauses/ACallChangesAFieldThatItLeavesOut.antt
clauses/Lookup.antt
clauses/MembersReadOffTwoArgumentsWaitEachForItsOwnTwin.antt
clauses/NothingDecidesAnImplicitThatARecursiveCallLeavesOut.antt
hits/ARecursionVariableWhoseTypeIsStuckAtTheRoot.antt
hits/ATuplePatternBesideAFaceThatIsNotMetAtAStepsCopy.antt
hits/FieldSplitBeneathCubeUnderDeterminedIndexMismatch.antt
REJECTIONS
