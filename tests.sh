set -euo pipefail
trap 'printf "Smoke test failed at line %s\n" "$LINENO" >&2' ERR
./cedar < examples/basic.antt
./cedar --surface --nf answer <<'ANTT'
pub data Bit : Type 0 where
  pub off on : Bit
pub record Pair : Type 0 where
  pub first : Bit
  pub second : Bit
pub abbrev answer : Bit
answer = on
ANTT
if printf '%s\n' 'pub mod A where' '  abbrev x : Type 0' '  x = Type 0' | ./cedar --surface 2>/dev/null; then exit 1; fi
surface_identity() {
    printf '%s\n' 'data Bit : Type 0 where' '  off on : Bit' \
        'abbrev same {u} : (A : Type u) (a : A) → Id A a a' 'same A a = refl' \
        'abbrev answer : Bit' 'answer = Prim.tr {0, 0} Bit on (λ x. Bit) on Prim.refl off' "$@"
}
[[ $(surface_identity | ./cedar --surface --nf answer) == off ]]
if surface_identity 'bad : Id Bit off on' 'bad = refl' | ./cedar --surface 2>/dev/null; then exit 1; fi
if surface_identity | ./cedar 2>/dev/null; then exit 1; fi
if ./cedar --surface </dev/null 2>/dev/null; then exit 1; fi
surface_identity 'data Id : Type 0 where' '  refl : Id' \
    'mine : Id' 'mine = refl' 'original : Prim.Id Bit on on' 'original = Prim.refl' | ./cedar --surface
surface_tuple() {
    printf '%s\n' 'data Bit : Type 0 where' '  off on : Bit' \
        'abbrev dup : Bit → Bit × Bit' 'dup x = (x, x)' \
        'abbrev dep : (x : Bit) × Id Bit x on × (Bit × Bit)' 'dep = (on, refl, (off, on))' \
        'abbrev test : Bit' 'test = let p = dup dep.2.0 in p.1' "$@"
}
[[ $(surface_tuple | ./cedar --surface --nf test) == off ]]
[[ $(surface_tuple | ./cedar --surface --nf dep) == '(on, refl, (off, on))' ]]
[[ $(surface_tuple 'record Wrap : Type 0 where' '  0 : Bit' 'abbrev w : Wrap' 'w = record { 0 = on }' | ./cedar --surface --nf w) == 'record {0 = on}' ]]
if surface_tuple 'bad : (x : Bit) × Id Bit x off' 'bad = (on, refl)' | ./cedar --surface 2>/dev/null; then exit 1; fi
if surface_tuple 'bad : Bit × Bit' 'bad = (on, off, on)' | ./cedar --surface 2>/dev/null; then exit 1; fi
if surface_tuple 'bad : Bit' 'bad = let p = dup Bit in on' | ./cedar --surface 2>/dev/null; then exit 1; fi
./cedar --surface <<'ANTT'
data 𝟙 : Type 0 where
  z≤n : 𝟙
record ⊤ : Type 0 where
data ⊥ : Type 0 where
data V : Type 0 where
  [] : V
abbrev the {ℓ'} : (A : Type ℓ') → A → A
the A x = x
abbrev k2ₓ : ⊤ → V
k2ₓ _ = the V []
abbrev pr : (A : Type 0) → IsProp A → (x y : A) → Prim.Path A x y
pr A h x y = h x y
ANTT
shared_pairs() {
    printf '%s\n' 'data B : Type 0 where' '  on off : B' \
        'abbrev f : (B → B → B) → B × B' 'f op = let p0 : B × B = (on, off) in'
    for ((i=1; i<=24; i++)); do
        prev=p$((i-1))
        printf '  let p%d : B × B = (op %s.0 %s.1, op %s.1 %s.0) in\n' "$i" "$prev" "$prev" "$prev" "$prev"
    done
    printf '  %s\n' "$1"
}
shared_pairs p24 | ./cedar --surface
if shared_pairs '(p24.0, B)' | ./cedar --surface 2>/dev/null; then exit 1; fi
circle_case() {
    printf '%s\n' 'data N : Type 0 where' '  z : N' '  s : N → N' \
        'data T : Type 0 where' '  pt : T' '  next : T → T' \
        '  loop : (i : 𝕀) → T [ i = 0 ↦ pt | i = 1 ↦ pt ]' \
        'abbrev f : T → (i : 𝕀) → N [ ]' 'f pt = λ i. z' \
        'f (next x) = λ i. f x 0' "f (loop j) = λ i. $1"
}
circle_case z | ./cedar --surface
if circle_case 's z' | ./cedar --surface 2>/dev/null; then exit 1; fi
flat_elim() {
    printf '%s\n' 'data N : Type 0 where' '  z : N' '  s : N → N' \
        'abbrev dbl : N → N' 'dbl n = elim n [ | s (p → h) ↦ s (s h) | z ↦ z ]' \
        'abbrev pred : N → N' 'pred = elim [ z ↦ z | s p ↦ p ]' \
        'abbrev out : N' 'out = elim (dbl (s z)) [ z ↦ z | s k ↦ k ]' "$@"
}
[[ $(flat_elim | ./cedar --surface --nf out) == 's z' ]]
flat_elim 'abbrev id : N → N' 'id x = elim x as (λ _. N) [ z ↦ x | s a ↦ x ]' | ./cedar --surface
for bad in 'z ↦ z' 'z ↦ z | z ↦ z' 'z ↦ x | s a ↦ a' 'z ↦ N | s a ↦ a'; do
    if flat_elim 'broken : N → N' "broken x = elim x [ $bad ]" | ./cedar --surface 2>/dev/null; then exit 1; fi
done
hidden_list() {
    printf '%s\n' 'data N : Type 0 where' '  z : N' '  s : N → N' \
        'infixr 5 ◌∷◌' 'data List (A : Type 0) : Type 0 where' \
        '  [] : List A' '  ◌∷◌ : A → List A → List A' \
        'abbrev len : {A : Type 0} → List A → N' 'len [] = z' \
        "len {T} (x ∷ xs) = s (len $1 xs)" 'abbrev one : List N' 'one = z ∷ []' \
        'abbrev n : N' 'n = len one'
}
[[ $(hidden_list '' | ./cedar --surface --nf n) == 's z' ]]
hidden_list '{A = T}' | ./cedar --surface
if hidden_list '{N}' | ./cedar --surface 2>/dev/null; then exit 1; fi
recursive_case() {
    printf '%s\n' 'data N : Type 0 where' '  z : N' '  s : N → N' \
        'abbrev f : N → N' 'f z = z' "f (s n) = elim n [ z ↦ f n | s (m → $1) ↦ m ]"
}
recursive_case _ | ./cedar --surface
if recursive_case h | ./cedar --surface 2>/dev/null; then exit 1; fi
nested_matrix() {
    printf '%s\n' 'data N : Type 0 where' '  z : N' '  s : N → N' \
        'abbrev deep : N → N' 'deep z = z' 'deep (s z) = s z' \
        'deep (s (s n)) = s (deep (s n))' \
        'abbrev both : N → N → N' 'both x z = x' 'both z (s n) = n' \
        "both (s m) (s n) = $1" 'abbrev out : N' 'out = both (deep (s (s z))) (s z)' \
        'abbrev fallback : N → N → N' 'fallback z z = s z' 'fallback _ _ = z' \
        'abbrev ok : Id N (fallback z (s z)) z' 'ok = refl' "${@:2}"
}
[[ $(nested_matrix 'both m n' | ./cedar --surface --nf out) == 's z' ]]
if nested_matrix 'both (s m) (s n)' | ./cedar --surface 2>/dev/null; then exit 1; fi
if nested_matrix 'both m n' 'bad : N → N' 'bad z = z' 'bad (s z) = z' | ./cedar --surface 2>/dev/null; then exit 1; fi
if nested_matrix 'both m n' 'bad : N → N' 'bad (s z) = z' 'bad _ = z' 'bad z = z' | ./cedar --surface 2>/dev/null; then exit 1; fi
varying_prefix() {
    printf '%s\n' 'data N : Type 0 where' '  z : N' '  s : N → N' \
        'data L : Type 0 where' '  nil : L' '  cons : N → L → L' \
        'abbrev bump : L → N → N' 'bump nil a = a' 'bump (cons x xs) z = x' \
        "bump (cons x xs) (s n) = bump (cons (s x) nil) $1" \
        'abbrev two : N' 'two = s (s z)' \
        'abbrev bumped : N' 'bumped = bump (cons z nil) two' \
        'abbrev skipped : N' 'skipped = bump nil two'
}
for form in bumped skipped; do
    [[ $(varying_prefix n | ./cedar --surface --nf "$form") == 's (s z)' ]]
done
if varying_prefix '(s n)' | ./cedar --surface 2>/dev/null; then exit 1; fi
tuple_patterns() {
    printf '%s\n' 'data N : Type 0 where' '  z : N' '  s : N → N' \
        'abbrev swap : N × N → N × N' 'swap (x , y) = (y , x)' \
        'abbrev count : N × N → N' 'count (z , b) = b' \
        'count (s a , b) = count (a , s b)' \
        'abbrev pick : (N × N) × N → N' 'pick ((x , y) , z) = x' \
        'pick ((x , y) , s z) = y' \
        'pick ((x , y) , s (s n)) = pick (swap (x , y) , n)' \
        'abbrev twice : N' 'twice = count (s z , s z)' \
        'abbrev picked : N' 'picked = pick ((z , s z) , twice)' \
        'data P : N → Type 0 where' '  at : (a : N) → P a' \
        'abbrev dep : (n : N) × P n → N' 'dep (n , p) = n' "$@"
}
[[ $(tuple_patterns | ./cedar --surface --nf twice) == 's (s z)' ]]
[[ $(tuple_patterns | ./cedar --surface --nf picked) == 's z' ]]
for bad in 'bad (a , b , c) = a' 'bad (a , a) = a' 'bad (z , b) = b'; do
    if tuple_patterns 'bad : N × N → N' "$bad" | ./cedar --surface 2>/dev/null; then exit 1; fi
done
if tuple_patterns 'bad : N × N → N' 'bad (z , b) = b' 'bad (s n , b) = bad (s n , b)' | ./cedar --surface 2>/dev/null; then exit 1; fi
dependent_matrix() {
    printf '%s\n' 'data N : Type 0 where' '  z : N' '  s : N → N' \
        'data B : Type 0 where' '  yes : B' '  no : B' \
        'abbrev T : B → Type 0' 'T yes = N' 'T no = B' \
        'abbrev out : (b : B) → T b → N → T b' \
        'out yes x z = x' 'out yes x (s k) = out yes (s x) k' "out no x k = $1" \
        'abbrev self : (n : N) → N → Id N n n' 'self z z = refl' \
        'self z (s k) = refl' 'self (s n) k = refl' \
        'abbrev twice : N' 'twice = out yes z (s (s z))' \
        'abbrev other : B' 'other = out no yes z' "${@:2}"
}
[[ $(dependent_matrix x | ./cedar --surface --nf twice) == 's (s z)' ]]
[[ $(dependent_matrix x | ./cedar --surface --nf other) == 'yes' ]]
if dependent_matrix z | ./cedar --surface 2>/dev/null; then exit 1; fi
if dependent_matrix x 'bad : B' 'bad = out no z z' | ./cedar --surface 2>/dev/null; then exit 1; fi
# Both recursive axes vary. The inner call must use its current
# wrapper field when it invokes the outer induction hypothesis.
sibling_fields() {
    printf '%s\n' 'data N : Type 0 where' '  z : N' '  s : N → N' \
        'data W : Type 0 where' '  wrap : N → W' \
        'abbrev add : N → N → N' 'add z y = y' 'add (s x) y = s (add x y)' \
        'abbrev f : W → N → N' 'f (wrap m) z = m' \
        'f (wrap z) (s n) = f (wrap z) n' \
        'f (wrap (s m)) (s n) = s (add (f (wrap (s m)) n) (f (wrap m) (s n)))' \
        'abbrev result : N' 'result = f (wrap (s (s z))) (s z)'
}
[[ $(sibling_fields | ./cedar --surface --nf result) == 's (s (s (s (s z))))' ]]
hidden_matrix() {
    printf '%s\n' 'data N : Type 0 where' '  z : N' '  s : N → N' \
        'data V : N → Type 0 where' '  make : (n : N) → V n' \
        'abbrev pack : (n : N) → V n' 'pack n = make n' \
        'abbrev go : {n : N} → V n → N → N' \
        'go {n = z} v m = m' 'go {n = s n} v z = s n' \
        "go {n = s n} v (s m) = $1" \
        'data Box : Type 0 where' '  box : {n : N} → V n → Box' \
        'abbrev view : Box → N' 'view (box {n = z} v) = z' \
        'view (box {n = s n} v) = n' \
        'abbrev sample : N' 'sample = go (pack (s z)) (s z)' \
        'abbrev out : N' 'out = view (box (pack sample))'
}
[[ $(hidden_matrix 'go (pack (s (s n))) m' | ./cedar --surface --nf sample) == 's (s z)' ]]
[[ $(hidden_matrix 'go {n = s (s n)} (pack (s (s n))) m' | ./cedar --surface --nf out) == 's z' ]]
for bad in 'go {bad = n} v m' 'go {n = z} v m' 'go v (s m)'; do
    if hidden_matrix "$bad" | ./cedar --surface 2>/dev/null; then exit 1; fi
done
# The common decreasing argument must have a data type before the
# earlier flag has been inspected, even for a two-level descent.
if printf '%s\n' 'data N : Type 0 where' '  z : N' '  s : N → N' \
    'data B : Type 0 where' '  yes : B' '  no : B' \
    'abbrev D : B → Type 0' 'D yes = N' 'D no = N' \
    'bad : (b : B) → D b → N' 'bad yes z = z' 'bad yes (s z) = z' \
    'bad yes (s (s n)) = bad yes n' 'bad no z = z' \
    'bad no (s z) = z' 'bad no (s (s n)) = bad no n' | ./cedar --surface 2>/dev/null; then exit 1; fi
indexed_matrix() {
    printf '%s\n' 'data N : Type 0 where' '  z : N' '  s : N → N' \
        'data V (A : Type 0) : N → Type 0 where' '  nil : V A z' \
        '  cons : {n : N} → A → V A n → V A (s n)' \
        'abbrev measure : {A : Type 0} → {n : N} → V A n → N → N' \
        'measure nil z = z' 'measure nil (s k) = s k' \
        "measure (cons {n = m} x xs) k = s (measure $1 xs k)" \
        'abbrev size : (n : N) → V N n → N → N' \
        'size n nil z = n' 'size n nil (s k) = n' 'size n (cons x xs) k = n' \
        'abbrev one : V N (s z)' 'one = cons z nil' \
        'abbrev out : N' 'out = measure one (size (s z) one z)'
}
[[ $(indexed_matrix '' | ./cedar --surface --nf out) == 's (s z)' ]]
indexed_matrix '{n = m}' | ./cedar --surface
if indexed_matrix '{n = s m}' | ./cedar --surface 2>/dev/null; then exit 1; fi
higher_universes() {
    printf '%s\n' 'data N : Type 0 where' '  z : N' '  s : N → N' \
        'abbrev idN : N → N' 'idN a = a' 'eq : Id (N → N) idN idN' 'eq = refl' \
        'abbrev step : N' 'step = J N z (λ b p. N) z z refl' \
        'abbrev big : Type 0' 'big = tr N z (λ b. Type 0) z refl N' \
        'pair : Id (N × N) (z , z) (z , z)' 'pair = refl' \
        'abbrev line {l} : (A : 𝕀 → Type l) → A 0 → A 1 → Type l' \
        'line A a b = (i : 𝕀) → A i [ i = 0 ↦ a | i = 1 ↦ b ]' \
        'abbrev same {l} : (A : Type l) → A → A → Type l' \
        'same A a b = line (λ _. A) a b' 'probe : same N z z' 'probe = λ i. z' \
        'infixr 30 ◌∙◌' \
        'abbrev ◌∙◌ {l} : {A : Type l} {a b c : A} → same A a b → same A b c → same A a c' \
        '◌∙◌ {a = a} p q = λ i. hcom 0 1 (p i) [ i = 0 ↦ j. a | i = 1 ↦ j. q j ]' \
        'abbrev rf {l} : {A : Type l} {a : A} → same A a a' 'rf {a = a} = λ i. a' \
        'abbrev apg {l k} : {A : Type l} {B : Type k} (f : A → B) {x y : A} → same A x y → same B (f x) (f y)' \
        'apg f p = λ i. f (p i)' \
        'data C : Type 0 where' '  base : C' \
        '  loop : (i : 𝕀) → C [ i = 0 ↦ base | i = 1 ↦ base ]' \
        'abbrev sq : same C base base' 'sq = loop ∙ loop' \
        'infixl 6 ◌+◌' 'abbrev ◌+◌ : N → N → N' 'z + n = n' 's m + n = s (m + n)' \
        'abbrev idr_z : same N (z + z) z' 'idr_z = rf' \
        'abbrev idr_s : (m : N) → same N (m + z) m → same N (s m + z) (s m)' \
        'idr_s m h = apg s h' \
        'abbrev idr : (m : N) → same N (m + z) m' \
        'idr = elim [ z ↦ rf | s (m → h) ↦ apg s h ]' \
        'abbrev add_suc : (m n : N) → same N (m + s n) (s (m + n))' \
        'add_suc = elim [ z ↦ λ n. rf | s (m → h) ↦ λ n. apg s (h n) ]' \
        'abbrev loop2 : C → C' \
        'loop2 = elim [ base ↦ base | loop i ↦ (loop ∙ loop) i ]' \
        'abbrev symp {l} : {A : Type l} {a b : A} → same A a b → same A b a' \
        'symp {A = A} {a = a} p = coe 0 1 (i. same A (p i) a) rf' \
        'abbrev to_line : N → (i : 𝕀) → N' \
        'to_line z = λ i. z' \
        'to_line (s n) = λ i. s (to_line n i)' \
        'abbrev swap_line : N → (i j : 𝕀) → N' \
        'swap_line z = λ i j. z' \
        'swap_line (s n) = λ i j. s (swap_line n j i)' \
        'abbrev elim_line : (A : Type 0) → A → N → (i : 𝕀) → A' \
        'elim_line A a n = elim n [ z ↦ λ i. a | s (k → h) ↦ λ i. h i ]' \
        'mutual' '  data Even : N → Type 0 where' '    ez : Even z' \
        '    es : {n : N} → Odd n → Even (s n)' \
        '  data Odd : N → Type 0 where' '    os : {n : N} → Even n → Odd (s n)' \
        'abbrev mutual' '  depthE : {n : N} → Even n → N' '  depthE ez = z' \
        '  depthE (es o) = s (depthO o)' '  depthO : {n : N} → Odd n → N' \
        '  depthO (os e) = s (depthE e)' \
        'abbrev d2 : N' 'd2 = depthE (es (os ez))' "$@"
}
nested_scrutinee() {
    printf '%s\n' 'data N : Type 0 where' '  z : N' '  s : N → N' \
        'abbrev f : N → N → N' 'f z y = y' "f (s m) y = elim m [ z ↦ $1 | s k ↦ z ]" \
        'abbrev out : N' 'out = f (s z) (s (s z))'
}
[[ $(nested_scrutinee 'f m (f m y)' | ./cedar --surface --nf out) == 's (s z)' ]]
rc=0
bad_nested_scrut=$(nested_scrutinee 'f m m' | ./cedar --diagnostic-tsv --surface 2>&1) || rc=$?
[[ $rc == 1 && $bad_nested_scrut == *'ScrutineeInCase'* ]]
rc=0
bad_field_scrut=$(printf '%s\n' 'data N : Type 0 where' '  z : N' '  s : N → N' \
    'data P : Type 0 where' '  mk : N → N → P' \
    'abbrev f : P → N' 'f (mk z n) = n' \
    'f (mk (s m) n) = elim n [ z ↦ z | s (k → hk) ↦ f (mk m n) ]' \
    | ./cedar --diagnostic-tsv --surface 2>&1) || rc=$?
[[ $rc == 1 && $bad_field_scrut == *'ScrutineeInCase'* ]]
higher_universes | ./cedar --surface
if higher_universes 'bad : Id (N → N) z z' 'bad = refl' | ./cedar --surface 2>/dev/null; then exit 1; fi
if higher_universes 'bad : same N z (s z)' 'bad = λ i. z' | ./cedar --surface 2>/dev/null; then exit 1; fi
hidden_module() {
    printf '%s\n' 'data N : Type 0 where' '  z : N' '  s : N → N' \
        'mod _ {A : Type 0} where' '  abbrev copy : A → A' \
        '  copy x = x' '  abbrev twice : A → A' '  twice x = copy (copy x)' \
        'abbrev out : N' "out = twice $1 (s z)"
}
[[ $(hidden_module '' | ./cedar --surface --nf out) == 's z' ]]
hidden_module '{A = N}' | ./cedar --surface
if hidden_module '{A = Type 0}' | ./cedar --surface 2>/dev/null; then exit 1; fi
infix_elim_and_product_index() {
    printf '%s\n' 'data N : Type 0 where' '  z : N' '  s : N → N' \
        'infixr 5 ◌∷◌' 'data L {l} (A : Type l) : Type l where' \
        '  [] : L A' '  ◌∷◌ : A → L A → L A' \
        'abbrev len {l} : {A : Type l} → L A → N' \
        'len = elim [ [] ↦ z | _ ∷ (_ → n) ↦ s n ]' \
        'abbrev three : N' 'three = len (z ∷ z ∷ z ∷ [])' \
        'data DT : N × N → Type 0 where' \
        '  dt0 : {a b : N} → DT (a , b)' \
        '  dt2 : {b : N} → DT (z , b)' \
        'abbrev mkDT : (a b : N) → DT (a , b)' \
        'mkDT a b = dt0 {a} {b}' \
        'data Dp : (a : N) × N → Type 0 where' \
        '  dp0 : (a : N) → Dp (a , a)' \
        'okDp : Dp (s z , s z)' 'okDp = dp0 (s z)' "$@"
}
[[ $(infix_elim_and_product_index | ./cedar --surface --nf three) == 's (s (s z))' ]]
if infix_elim_and_product_index 'bad : Dp (z , s z)' 'bad = dp0 z' | ./cedar --surface 2>/dev/null; then exit 1; fi
flat_after_prefix() {
    printf '%s\n' 'data N : Type 0 where' '  z : N' '  s : N → N' \
        'abbrev total : N → N → N' 'total a z = a' "total a (s b) = total (s a) $1" \
        'abbrev pick : N → N → N → N' 'pick z z = λ a. a' \
        'pick z (s n) = λ a. n' 'pick (s n) b = λ a. n' \
        'abbrev out : N' 'out = pick z z (total z (s (s z)))'
}
[[ $(flat_after_prefix b | ./cedar --surface --nf out) == 's (s z)' ]]
if flat_after_prefix '(s b)' | ./cedar --surface 2>/dev/null; then exit 1; fi
mutual_functions() {
    printf '%s\n' 'data N : Type 0 where' '  z : N' '  s : N → N' \
        'abbrev mutual' '  f : N → N → N' '  f a z = a' \
        "  f a (s n) = $1" '  g : N → N' '  g z = z' '  g (s n) = f (s z) n' \
        'abbrev value : N' 'value = f z (s (s z))'
}
[[ $(mutual_functions 's (g n)' | ./cedar --surface --nf value) == 's (s z)' ]]
for call in 'g (s n)' 'f z (s n)' 'g (λ x. x)' 'g a' 'f z n n'; do
    if mutual_functions "$call" | ./cedar --surface 2>/dev/null; then exit 1; fi
done
mutual_deep() {
    printf '%s\n' 'data N : Type 0 where' '  z : N' '  s : N → N' \
        'mutual' '  f : N → N' '  f z = z' '  f (s z) = z' \
        '  f (s (s n)) = s (g n)' '  g : N → N' '  g z = z' '  g (s n) = f n' \
        'proof : Id N (f (s (s (s z)))) (s z)' "$@" 'proof = refl'
}
mutual_deep 'unfolding f' | ./cedar --surface
if mutual_deep | ./cedar --surface 2>/dev/null; then exit 1; fi
rc=0
bad_mutual_u=$(printf '%s\n' 'data N : Type 0 where' '  z : N' '  s : N → N' \
    'mutual' '  size : N → N' '  size z = z' '  size (s n) = s (size n)' \
    '  Shape : N → Type 0' '  Shape z = N' '  Shape (s n) = N → Shape n' \
    | ./cedar --diagnostic-tsv --surface 2>&1) || rc=$?
[[ $rc == 1 && $bad_mutual_u == *'TypeMismatch'* && $bad_mutual_u == *'Shape'* ]]
rc=0
bad_hidden_call=$(printf '%s\n' 'data N : Type 0 where' '  z : N' '  s : N → N' \
    'infixr 5 ◌∷◌' 'data L {l} (A : Type l) : Type l where' \
    '  [] : L A' '  ◌∷◌ : A → L A → L A' \
    'abbrev countWith {l} : {A B : Type l} → (B → N) → L A → N' \
    'countWith w [] = z' 'countWith w (x ∷ xs) = s (countWith (λ b. z) xs)' \
    | ./cedar --diagnostic-tsv --surface 2>&1) || rc=$?
[[ $rc == 1 && $bad_hidden_call == *'Unsolved'* && $bad_hidden_call == *'countWith'* ]]
function_children() {
    printf '%s\n' 'data N : Type 0 where' '  z : N' '  s : N → N' \
        'data Tree : Type 0 where' '  leaf : Tree' '  up : Tree → Tree' \
        '  branch : (N → Tree) → Tree' \
        'abbrev depth : Tree → N' 'depth leaf = z' 'depth (up t) = s (depth t)' \
        'depth (branch g) = depth (g (s z))' \
        'abbrev deep : Tree → N' 'deep leaf = z' 'deep (up leaf) = s z' \
        'deep (up (up t)) = s (s (deep t))' \
        'deep (up (branch g)) = s (deep (g (s z)))' 'deep (branch g) = deep (g z)' \
        'abbrev build : N → Tree' 'build z = leaf' 'build (s k) = up (build k)' \
        'abbrev a : N' 'a = depth (up (branch build))' \
        'abbrev b : N' 'b = deep (up (branch build))' \
        'abbrev c : N' 'c = deep (branch build)' \
        'data I : N → Type 0 where' '  stop : (n : N) → I n' \
        '  step : (x : N) → ((y : N) → N → I y) → I x' \
        'abbrev val : (n : N) → I n → N' 'val n (stop m) = m' \
        'val n (step x g) = val (s x) (g (s x) z)' \
        'abbrev d : N' 'd = val z (step z (λ k j. stop k))' "$@"
}
[[ $(function_children | ./cedar --surface --nf a) == 's (s z)' ]]
[[ $(function_children | ./cedar --surface --nf b) == 's (s z)' ]]
[[ $(function_children | ./cedar --surface --nf c) == 'z' ]]
[[ $(function_children | ./cedar --surface --nf d) == 's z' ]]
for field in 'g' '(g z z)' '(g Tree)' '(branch g)'; do
    if function_children 'bad : Tree → N' 'bad leaf = z' 'bad (up x) = z' "bad (branch g) = bad $field" | ./cedar --surface 2>/dev/null; then exit 1; fi
done
if function_children 'bad : (n : N) → I n → N' 'bad n (stop m) = m' 'bad n (step x g) = bad z (g (s x) z)' | ./cedar --surface 2>/dev/null; then exit 1; fi
below_cases() {
    printf '%s\n' 'data N : Type 0 where' '  z : N' '  s : N → N' \
        'abbrev third : N → N' 'third z = z' 'third (s z) = z' 'third (s (s z)) = z' \
        'third (s (s (s k))) = s (third k)' \
        'data T : Type 0 where' '  leaf : T' '  fork : T → T → T' \
        'abbrev count : T → N' 'count leaf = z' 'count (fork a leaf) = s (count a)' \
        'count (fork a (fork b c)) = count b' \
        'abbrev triple : N' 'triple = s (s (s z))' \
        'abbrev checkThird : N' 'checkThird = third (s (s (s triple)))' \
        'abbrev child : N' 'child = count (fork leaf (fork (fork leaf leaf) leaf))' "$@"
}
[[ $(below_cases | ./cedar --surface --nf checkThird) == 's (s z)' ]]
[[ $(below_cases | ./cedar --surface --nf child) == 's z' ]]
if below_cases 'wrong : Id N child z' 'wrong = refl' | ./cedar --surface 2>/dev/null; then exit 1; fi
surface_bool() {
    printf '%s\n' 'data Bool : Type 0 where' '  yes no : Bool' \
        'abbrev id : Bool → Bool' 'id x = x' 'abbrev answer : Bool' 'answer = id no'
}
[[ $(surface_bool | ./cedar --surface --nf answer) == no ]]
if surface_bool | ./cedar; then exit 1; fi
./cedar --surface <<'ANTT'
data Bit : Type 0 where
  low high : Bit
abbrev keep : (i : 𝕀) (φ : 𝔽) → [φ] → Bit → Bit
keep i φ x = x
abbrev endpoint : (i : 𝕀) → [i = 0] → Bit
endpoint i = low
abbrev line : (i : 𝕀) → Bit [ i = 0 ↦ low | i = 1 ↦ low ]
line i = low
abbrev copyLine : (i : 𝕀) → Bit [ i = 0 ↦ low | i = 1 ↦ low ]
copyLine i = line i
abbrev getEnd : Bit
getEnd = copyLine 1
abbrev constantLine : (x : Bit) → (i : 𝕀) → Bit [ i = 0 ↦ x | i = 1 ↦ x ]
constantLine x _ = x
abbrev first : Bit → Bit → Bit → Bit
first x _ _ = x
abbrev compose : (x : Bit) → (i : 𝕀) → Bit
compose x i = hcom 0 1 x [ i = 0 ↦ j. x | i = 1 ↦ j. x ]
abbrev transport : (A : Type 0) (x : A) (s : 𝕀) → A
transport A x s = com 0 s (i. A) x [ s = 1 ↦ j. x ]
abbrev Loop : Bit → Type 0
Loop x = (i : 𝕀) → Bit [ i = 0 ↦ x | i = 1 ↦ x ]
abbrev atStart : (x : Bit) → Loop x → Bit
atStart x p = p 0
abbrev Path : Bit → Bit
Path x = x
abbrev named : Bit
named = Path low
abbrev shadow : Bit → Bit
shadow PathP = PathP
ANTT
./cedar --surface <<'ANTT'
abbrev Alias {ℓ} : Type ℓ → Type ℓ
Alias A = A
record Parcel (A : Type 0) (a : Alias A) : Type 1 where
  B : Type 0
  value : Alias B
  line : (i : 𝕀) → Alias A [ ]
data Pack (A : Type 0) : Type 0 where
  pack : Alias A → Pack A
  linePack : ((i : 𝕀) → Alias A [ ]) → Pack A
abbrev Square : (A : Type 0) → A → Type 0
Square A a = (i j : 𝕀) → A [ i = 0 ↦ a | j = 1 ↦ a ]
abbrev fill : (A : Type 0) (a : A) → Square A a
fill A a = λ i j. a
abbrev nested : (A : Type 0) (a : A) → Type 0
nested A a = (i : 𝕀) → (j : 𝕀) → A [ j = 0 ↦ a ] [ i = 1 ↦ λ j. a ]
abbrev Cube : Type 1
Cube = (i j k : 𝕀) → Type 0 [ ]
ANTT
./cedar --surface <<'ANTT'
data Box {ℓ} (A : Type ℓ) : Type ℓ where
  wrap : A → Box A
record Cell {ℓ} (A : Type ℓ) : Type ℓ where
  value : A
mod _ {κ} (B : Type κ) (x : Box B) (y : Cell B) where
  abbrev getBox : Box B
  getBox = x
  abbrev getCell : Cell B
  getCell = y
ANTT
opening_block() {
    printf '%s\n' 'data Bit : Type 0 where' '  on : Bit' 'hidden : Bit' 'hidden = on' \
        'mod _ where' '  unfolding hidden' \
        "  ${1}inside : Path Bit hidden on" '  inside = λ _. on' "$2"
}
opening_block '' '' | ./cedar --surface
rc=0
opening_block 'abbrev ' '' | ./cedar --surface 2>/dev/null || rc=$?
[[ $rc == 1 ]]
rc=0
opening_block '' $'outside : Path Bit hidden on\noutside = λ _. on' | ./cedar --surface 2>/dev/null || rc=$?
[[ $rc == 1 ]]
inline_helper() {
    printf '%s\n' 'data Bit : Type 0 where' '  off on : Bit' \
        'data Box {ℓ} (A : Type ℓ) : Type ℓ where' '  mk : A → Box A' \
        'mod _ {ℓ} (A : Type ℓ) where' \
        '  abbrev unbox : Box A → A' '  unbox (mk a) = a' \
        '  abbrev read : Box A → A' '  read x = go x where' \
        '    go : Box A → A' '    go y = unbox y' \
        'abbrev answer : Bit' "answer = $1"
}
[[ $(inline_helper 'read Bit (mk on)' | ./cedar --surface --nf answer) == on ]]
rc=0
inline_helper 'go (mk on)' | ./cedar --surface 2>/dev/null || rc=$?
[[ $rc == 1 ]]
parameter_cases() {
    printf '%s\n' 'data Bit : Type 0 where' '  off on : Bit' \
        'data Chain {ℓ} (A : Type ℓ) : Type ℓ where' \
        '  end : A → Chain A' '  more : Chain A → Chain A' \
        'mod _ {κ} (A : Type κ) where' \
        '  abbrev last : Chain A → A' '  last (end x) = x' "  last (more xs) = $1" \
        'abbrev answer : Bit' 'answer = last Bit (more (end on))'
}
[[ $(parameter_cases 'last xs' | ./cedar --surface --nf answer) == on ]]
for bad in 'xs' 'last (more xs)'; do
    rc=0
    parameter_cases "$bad" | ./cedar --surface 2>/dev/null || rc=$?
    [[ $rc == 1 ]]
done
level_module() {
    printf '%s\n' 'data Bit : Type 0 where' '  off on : Bit' \
        'mod _ {ℓ} (A : Type ℓ) (x : A) where' \
        '  abbrev choose : A' '  choose = x' \
        '  abbrev relay : A' '  relay = choose' \
        'abbrev answer : Bit' "answer = $1"
}
[[ $(level_module 'relay Bit on' | ./cedar --surface --nf answer) == on ]]
[[ $(level_module 'relay {0} Bit off' | ./cedar --surface --nf answer) == off ]]
for bad in 'relay {ℓ} Bit on' 'relay {1} Bit on' 'relay {0,0} Bit on'; do
    rc=0
    level_module "$bad" | ./cedar --surface 2>/dev/null || rc=$?
    [[ $rc == 1 ]]
done
nested_module() {
    printf '%s\n' 'data Bit : Type 0 where' '  off on : Bit' \
        'mod _ (A : Type 0) (x : A) where' \
        '  abbrev outer : A' '  outer = x' \
        '  mod _ (y : A) where' '    abbrev inner : A' '    inner = outer' \
        '  mod _ (z : A) where' '    abbrev sibling : A' '    sibling = inner z' \
        '  abbrev after : A' '  after = sibling x' \
        'abbrev answer : Bit' "answer = $1"
}
[[ $(nested_module 'sibling Bit on off' | ./cedar --surface --nf answer) == on ]]
[[ $(nested_module 'after Bit off' | ./cedar --surface --nf answer) == off ]]
module_split() {
    printf '%s\n' 'data Nat : Type 0 where' '  zero : Nat' '  suc : Nat → Nat' \
        'mod _ (i : 𝕀) (seed : Nat) where' \
        '  abbrev run : Nat → Nat' '  run zero = seed' "$1" \
        'abbrev answer : Nat' 'answer = run 0 (suc zero) (suc (suc zero))'
}
[[ $(module_split '  run (suc n) = run n' | ./cedar --surface --nf answer) == 'suc zero' ]]
rc=0
module_split 'run (suc n) = run n' | ./cedar --surface 2>/dev/null || rc=$?
[[ $rc == 1 ]]
module_example() {
    printf '%s\n' 'data Bit : Type 0 where' '  off on : Bit' \
        'mod _ (A : Type 0) (x : A) where' \
        '  abbrev first : A' '  first = x' \
        '  abbrev again : A' '  again = first' \
        '  data Box : Type 0 where' '    pack : A → Box' \
        '  record Container : Type 0 where' '    field : Box' \
        'abbrev answer : Bit' "answer = $1"
}
[[ $(module_example 'again Bit on' | ./cedar --surface --nf answer) == on ]]
for bad in x 'again Bit' 'again Bit (Type 0)'; do
    rc=0
    module_example "$bad" | ./cedar --surface 2>/dev/null || rc=$?
    [[ $rc == 1 ]]
done
local_example() {
    printf '%s\n' 'data Bit : Type 0 where' '  off on : Bit' \
        'abbrev keep : Bit → Bit' 'keep b = read b' '  where' \
        '    captured : Bit' "    captured = $1" \
        '    read : Bit → Bit' '    read x = captured' \
        'abbrev answer : Bit' "answer = $2"
}
[[ $(local_example b 'keep on' | ./cedar --surface --nf answer) == on ]]
rc=0
local_example b captured | ./cedar --surface 2>/dev/null || rc=$?
[[ $rc == 1 ]]
local_recursion() {
    printf '%s\n' 'data Nat : Type 0 where' '  zero : Nat' '  suc : Nat → Nat' \
        'abbrev run : Nat → Nat' 'run x = go zero (suc zero)' '  where' \
        '    go : Nat → Nat → Nat' '    go a zero = x' "    go a (suc n) = $1" \
        'abbrev answer : Nat' 'answer = run (suc zero)'
}
[[ $(local_recursion 'go a n' | ./cedar --surface --nf answer) == 'suc zero' ]]
rc=0
local_recursion 'go a x' | ./cedar --surface 2>/dev/null || rc=$?
[[ $rc == 1 ]]
silent_call() {
    printf '%s\n' 'data Bit : Type 0 where' '  off on : Bit' \
        'abbrev gate : (i : 𝕀) → [ i = 0 ] → Bit → Bit' 'gate i x = x' \
        'abbrev answer : Bit' "answer = gate $1 on"
}
[[ $(silent_call 0 | ./cedar --surface --nf answer) == on ]]
rc=0
msg=$(silent_call 1 | ./cedar --surface 2>&1) || rc=$?
[[ $rc == 1 && $msg == *'cofibration not entailed'* ]]
# An omitted middle argument must agree with both path endpoints.
path_call() {
    printf '%s\n' 'data Bit : Type 0 where' '  off on : Bit' "${2-}" \
        'abbrev choose : (A : Type 0) {x : A} → (Path A x x → A) → Path A x x → A' \
        'choose A f p = f p' 'abbrev answer : Bit' "answer = choose Bit (λ p. p 0) (λ i. $1)"
}
[[ $(path_call on | ./cedar --surface --nf answer) == on ]]
rc=0
path_call 'Type 0' | ./cedar --surface 2>/dev/null || rc=$?
[[ $rc == 1 ]]
# The first endpoint gives a well-typed candidate. The second must
# still be checked against it, even when the path is an assumption.
rc=0
msg=$(path_call 'link i' 'axiom link : Path Bit on off' |
    ./cedar --surface --allow-axioms 2>&1) || rc=$?
[[ $rc == 1 && $msg == *'path boundary mismatch'* ]]
# Compare the optimized prefix with a direct constructor expression.
nested_nf() {
    printf '%s\n' 'data Nat : Type 0 where' '  zero : Nat' '  suc : Nat → Nat' \
        'abbrev bump : Nat → Nat → Nat' 'bump _ n = suc n' \
        'abbrev answer : Nat' "answer = $1" | ./cedar --surface --nf answer
}
direct=$(nested_nf 'suc (suc (suc zero))')
repeated=$(nested_nf 'bump zero (bump zero (bump zero (zero)))')
[[ -n $direct && $direct == "$repeated" ]]
# Exercise parsing and type checking past the recursive depth limit.
# The unresolved leaf must still be diagnosed before the depth limit.
nested=$(printf 'wrap Bit (%.0s' {1..1200})
ends=$(printf ')%.0s' {1..1200})
printf '%s\n' 'data Bit : Type 0 where' '  on : Bit' \
    'abbrev wrap : (A : Type 0) → A → A' 'wrap A a = a' \
    'abbrev chain : Bit' "chain = ${nested}on${ends}" | ./cedar --surface
rc=0
msg=$(printf '%s\n' 'data Bit : Type 0 where' '  on : Bit' \
    'abbrev wrap : (A : Type 0) → A → A' 'wrap A a = a' \
    'abbrev chain : Bit' "chain = ${nested}unknownLeaf${ends}" | ./cedar --surface 2>&1) || rc=$?
[[ $rc == 1 && $msg == *'unknown name'* ]]
surface_reject() {
    local rc=0
    printf '%s\n' "$@" | ./cedar --surface 2>/dev/null || rc=$?
    [[ $rc == 1 ]]
}
surface_reject 'data Bool : Type 0 where' '  yes yes : Bool'
surface_reject 'data Bool : Type 0 where' '  yes no : Bool' 'abbrev bad : Bool → Bool' 'bad yes = no'
surface_reject 'axiom postulate : Type 0'
surface_reject 'data Bit : Type 0 where' '  on : Bit' 'abbrev bad : (h : Bit → Bit → Bit) → Bit' 'bad h = h on 0'
surface_reject 'data Bit : Type 0 where' '  on : Bit' 'abbrev bad : (h : Bit → Path Bit on on) → Bit' 'bad h = h on on'
surface_reject 'abbrev outer : Type 1' 'outer = Type 0 where'
surface_reject 'abbrev outer : Type 1' 'outer = Type 0 where' '  unused : Type 0' '  unused = Type 0'
surface_reject 'mod _ (A : Type 0) where' '  abbrev escaped : Type 0' 'escaped = A'
surface_reject 'mod _ (A : Type 0) (A : Type 0) where' '  abbrev bad : Type 0' '  bad = A'
surface_reject 'abbrev outer : Type 1' 'outer = Type 0' '  where' '    unused : Type 0' '    unused = Type 0'
surface_reject 'abbrev outer : Type 1' 'outer = Type 0' '  where' '    loop : Type 1' '    loop = loop'
surface_reject 'data Bit : Type 0 where' '  low high : Bit' 'abbrev bad : (i j : 𝕀) → Bit [ j = 0 ↦ low ]' 'bad = λ i j. high'
surface_reject 'data Bit : Type 0 where' '  low high : Bit' 'abbrev bad : Type 0' 'bad = (i j : 𝕀) → Bit [ i = 0 ↦ low | j = 1 ↦ high ]'
surface_reject 'data Bit : Type 0 where' '  low high : Bit' 'abbrev bad : Bit' 'bad = com 0 1 (i. Bit) low [ 0 = 0 ↦ j. high ]'
surface_reject 'data Bit : Type 0 where' '  low high : Bit' 'abbrev bad : Bit' 'bad = hcom 0 1 low [ 0 = 0 ↦ j. high ]'
surface_reject 'data Bit : Type 0 where' '  low : Bit' 'abbrev wrap : (A : Type 0) → A → A' 'wrap A a = a' 'abbrev bad : Bit' 'bad = wrap Bit (wrap Bit (Bit))'
for side in 0 1; do
    surface_reject 'data Bit : Type 0 where' '  low high : Bit' \
        "abbrev bad : (i : 𝕀) → Bit [ i = $side ↦ high ]" 'bad i = low'
done
surface_reject 'data Bool : Type 0 where' '  yes no : Bool' 'abbrev bad : Path Bool yes no' 'bad = ⟨i⟩ yes'
surface_reject 'abbrev bad : Type 0' 'bad = Type 0'
surface_reject 'abbrev bad : Type 0' 'bad = _'
nat_cases() {
    printf '%s\n' 'data N : Type 0 where' '  z : N' '  s : N → N' 'abbrev dbl : N → N' "$@"
}
[[ $(nat_cases 'dbl (s n) = s (s (dbl n))' 'dbl z = z' 'abbrev two : N' 'two = dbl (s z)' | ./cedar --surface --nf two) == 's (s z)' ]]
family_callback() {
    printf '%s\n' 'data Bit : Type 0 where' '  on off : Bit' \
        'abbrev use {ℓ} : {B : Bit → Type ℓ} → ((x : Bit) → B x → Bit) → Bit' \
        'use f = on' "abbrev test : (P : Bit → Type 0) (f : (x : Bit) → $1 → Bit) → Bit" \
        'test P f = use f'
}
family_callback 'P x' | ./cedar --surface
rc=0
family_callback '[ 0 = 0 ]' | ./cedar --surface 2>/dev/null || rc=$?
[[ $rc == 1 ]]
partial_callback() {
    printf '%s\n' 'data Bit : Type 0 where' '  on off : Bit' \
        'abbrev use {ℓ} : {X : Type ℓ} → (X → Bit) → Bit' 'use f = on' \
        "abbrev run : (i : 𝕀) (f : [ i = 0 ] → Bit → Bit) → [ i = $1 ] → Bit" \
        'run i f = use f'
}
partial_callback 0 | ./cedar --surface
rc=0
msg=$(partial_callback 1 | ./cedar --surface 2>&1) || rc=$?
[[ $rc == 1 && $msg == *'cofibration not entailed'* ]]
./cedar --surface <<'ANTT'
data Bit : Type 0 where
  on off : Bit
abbrev keep : {A : Type 0} → A → A
keep a = a
abbrev use : {A B : Type 0} → (A → B) → A → B
use f x = f x
abbrev readPath : (h : Bit → Path Bit on off) → (i : 𝕀) → Bit
readPath h i = h on i
abbrev at : (p : Path Bit on off) → Bit
at p = keep (p 0)
abbrev test : Bit
test = use (λ x. let y : Bit = x in keep y) on
ANTT
surface_reject 'data Bit : Type 0 where' '  on : Bit' 'abbrev keep : {A : Type 0} → A → A' 'keep a = a' 'abbrev bad : Bit' 'bad = let y : Bit = Type 0 in keep y'
./cedar --surface <<'ANTT'
abbrev apply {ℓ} : {A : Type ℓ} → (A → A) → A → A
apply f x = f x
abbrev identity {ℓ} : (B : Type ℓ) → B → B
identity B = apply (λ x. x)
ANTT
annotated_callback() {
    printf '%s\n' 'data Bit : Type 0 where' '  on : Bit' \
        'data Unit : Type 0 where' '  unit : Unit' \
        'abbrev run : {A B : Type 0} → (A → B) → A → B' 'run f a = f a' \
        'abbrev answer : Bit' "answer = run (λ (x : $1). on) on"
}
[[ $(annotated_callback Bit | ./cedar --surface --nf answer) == on ]]
rc=0
annotated_callback Unit | ./cedar --surface 2>/dev/null || rc=$?
[[ $rc == 1 ]]
./cedar --surface <<'ANTT'
data Bit : Type 0 where
  on off : Bit
abbrev run : {A B : Type 0} → (A → B) → A → B
run f a = f a
abbrev project : Bit × Bit → Bit
project p = run (λ r. r.1) p
data Box (A : Type 0) : Type 0 where
  item : A → Box A
  edge : (x : A) (i : 𝕀) → Box A [ i = 0 ↦ hcom 0 1 (item x) [ ] ]
ANTT
two_types() {
    printf '%s\n' 'data Bit : Type 0 where' '  on off : Bit' \
        'data Unit : Type 0 where' '  unit : Unit' \
        'abbrev first {ℓ} : {X Y : Type ℓ} → X → Y → X' \
        'first x y = x' 'abbrev answer : Bit' "answer = $1"
}
[[ $(two_types 'first on unit' | ./cedar --surface --nf answer) == on ]]
for bad in 'first unit on' 'first on Bit'; do
    rc=0
    two_types "$bad" | ./cedar --surface 2>/dev/null || rc=$?
    [[ $rc == 1 ]]
done
implicit_surface() {
    printf '%s\n' 'data N : Type 0 where' '  z : N' '  s : N → N' \
        'pub abbrev ident : {A : Type 0} → A → A' 'ident {A = T} x = x' \
        'pub abbrev applyId : {A : Type 0} → (A → A) → A → A' 'applyId {A} f x = f x' \
        'pub abbrev answer : N' 'answer = applyId {N} (ident {N}) (s z)'
}
implicit_output=$(implicit_surface | ./cedar --diagnostic-tsv --surface --nf answer 2>&1) || {
    printf '%s\n' "$implicit_output" >&2
    exit 1
}
[[ $implicit_output == *'s z'* ]]
if printf '%s\n' 'abbrev ident : {A : Type 0} → A → A' 'ident {B = T} x = x' | ./cedar --surface 2>/dev/null; then exit 1; fi
omitted_surface() {
    implicit_surface
    printf '%s\n' 'abbrev autoId : {A : Type 0} → A → A' 'autoId x = x' \
        'abbrev later : {A : Type 0} {x : A} → A → A' 'later {x = chosen} _ = chosen' \
        'abbrev out : N' 'out = autoId {N} (later {N} {z} (s z))'
}
[[ $(omitted_surface | ./cedar --surface --nf out) == 'z' ]]
surface_reject 'abbrev explicit : (A : Type 0) → A → A' 'explicit {A} x = x'
mutual_surface() {
    printf '%s\n' 'mutual' '  data Even : Type 0 where' '    base : Even' \
        '    stepE : Odd → Even' '  data Odd : Type 0 where' '    stepO : Even → Odd' "$@"
}
[[ $(mutual_surface 'abbrev two : Even' 'two = stepE (stepO base)' | ./cedar --surface --nf two) == 'stepE (stepO base)' ]]
mutual_surface 'mutual' '  data Tree (A : Type 0) : Type 0 where' \
    '    tree : Forest A → Tree A' '  data Forest (A : Type 0) : Type 0 where' \
    '    empty : Forest A' '    more : Tree A → Forest A' | ./cedar --surface
surface_reject 'mutual' '  data A : Type 0 where' '    a : B' '  data B : Type 0 where'
surface_reject 'mutual' '  data A (X : Type 0) : Type 0 where' '  data B (X : Type 1) : Type 0 where'
surface_reject 'mutual' '  data A : Type 0 where' '    bad : (B → A) → A' '  data B : Type 0 where'
surface_reject 'data D {l} : Type l where' '  bad : D {l}'
surface_reject 'data D {l} : Type l where' '  bad : D {l} → D'
printf '%s\n' 'data D {l} : Type l where' '  ok : D → D' | ./cedar --surface
rc=0
after_block=$(mutual_surface 'abbrev broken : Unknown' | ./cedar --surface 2>&1) || rc=$?
[[ $rc == 1 && $after_block == *'line 7:'* ]]
implicit_data() {
    printf '%s\n' 'data N : Type 0 where' '  z : N' '  s : N → N' \
        'data Eq {A : Type 0} (x : A) : A → Type 0 where' '  rf : Eq x x' \
        'data Forest {A B : Type 0} : Type 0 where' '  leaf : A → B → Forest' \
        '  branch : Forest → Forest' "$@"
}
implicit_data 'abbrev same : Eq {N} z z' 'same = rf' | ./cedar --surface
implicit_data 'abbrev same : Eq z z' 'same = rf' | ./cedar --surface
implicit_data 'infix 4 ◌≡◌' 'data ◌≡◌ {A : Type 0} (x : A) : A → Type 0 where' \
    '  ident : x ≡ x' 'same : z ≡ z' 'same = ident' | ./cedar --surface
if implicit_data 'wrong : Eq z (s z)' 'wrong = rf' | ./cedar --surface 2>/dev/null; then exit 1; fi
if implicit_data 'abbrev wrong : Eq {N} z (s z)' 'wrong = rf' | ./cedar --surface 2>/dev/null; then exit 1; fi
if implicit_data | ./cedar 2>/dev/null; then exit 1; fi
operator_patterns() {
    printf '%s\n' 'data N : Type 0 where' '  z : N' '  s : N → N' \
        'infixr 5 ◌∷◌' 'data L {l} (A : Type l) : Type l where' \
        '  [] : L A' '  ◌∷◌ : A → L A → L A' \
        'abbrev map {l k} : {A : Type l} {B : Type k} → (A → B) → L A → L B' \
        'map f [] = []' 'map f (x ∷ xs) = f x ∷ map f xs' \
        'abbrev pairs : L N → N' 'pairs [] = z' 'pairs (x ∷ []) = z' \
        'pairs (x ∷ y ∷ rest) = s (pairs rest)' \
        'abbrev ns : L N' 'ns = map s (z ∷ s z ∷ z ∷ [])' \
        'abbrev total : N' 'total = pairs ns'
}
[[ $(operator_patterns | ./cedar --surface --nf ns) == 's z ∷ s (s z) ∷ s z ∷ []' ]]
[[ $(operator_patterns | ./cedar --surface --nf total) == 's z' ]]
captured_patterns() {
    operator_patterns
    printf '%s\n' 'abbrev pick {l} : {A : Type l} → L A → L A' \
        'pick [] = []' 'pick (x ∷ []) = []' 'pick (x ∷ y ∷ xs) = y ∷ pick xs' \
        'abbrev picked : L N' 'picked = pick (z ∷ s z ∷ z ∷ [])' \
        'abbrev outer : N → N → N' 'outer k n = go n' '  where' \
        '    go : N → N' '    go z = k' '    go (s z) = k' \
        '    go (s (s m)) = s (go m)' \
        'abbrev from-outer : N' 'from-outer = outer (s z) (s (s z))'
}
[[ $(captured_patterns | ./cedar --surface --nf picked) == 's z ∷ []' ]]
[[ $(captured_patterns | ./cedar --surface --nf from-outer) == 's (s z)' ]]
# A chain of shared closed products has linear source size. A check
# must still reject the wrong first argument of the final family.
shared_products() {
    printf '%s\n' 'data N : Type 0 where' '  z : N' '  s : N → N' \
        'abbrev dup : {T : Type 0} → T → T × T' 'dup a = (a , a)' \
        'data Box (n : N) {T : Type 0} (v : T) : Type 0 where' '  mk : Box n v' \
        'abbrev start : {T : Type 0} (v : T) → Box z v' 'start v = mk' 'f : N → N'
    printf 'f v0 = '
    for ((i=1;i<=23;i++)); do printf 'let v%d = dup v%d in ' "$i" "$((i-1))"; done
    printf 'let witness : Box %s v23 = start v23 in z\n' "$1"
}
shared_products z | ./cedar --surface
rc=0
shared_failure=$(shared_products '(s z)' | ./cedar --diagnostic-tsv --surface 2>&1) || rc=$?
[[ $rc == 1 && $shared_failure == *'TypeMismatch'* ]] || {
    printf 'Unexpected result checking shared product mismatch %s\n' "$shared_failure" >&2
    exit 1
}
sibling_patterns() {
    printf '%s\n' 'data N : Type 0 where' '  z : N' '  s : N → N' \
        'mutual' '  data Tree {l} (A : Type l) : Type l where' \
        '    tree : A → Forest A → Tree A' \
        '  data Forest {l} (A : Type l) : Type l where' \
        '    empty : Forest A' '    link : Tree A → Forest A → Forest A' \
        'abbrev width {l} : {A : Type l} → Forest A → N' \
        'width empty = z' 'width (link t ts) = s (width ts)' \
        'abbrev sample : N' 'sample = width (link (tree z empty) empty)' "$@"
}
[[ $(sibling_patterns | ./cedar --surface --nf sample) == 's z' ]]
if sibling_patterns 'bad : Forest N → N' 'bad empty = z' 'bad (link t ts) = bad t' | ./cedar --surface 2>/dev/null; then exit 1; fi
surface_points() {
    printf '%s\n' 'data N : Type 0 where' '  z : N' '  s : N → N' \
        'data V (A : Type 0) : N → Type 0 where' '  nil : V A z' \
        '  cons : {n : N} → A → V A n → V A (s n)' \
        'abbrev one : V N (s z)' 'one = cons {n = z} z nil' \
        'abbrev two : V N (s (s z))' 'two = cons z one' \
        'abbrev copy : V N (s z)' 'copy = cons z nil' \
        'abbrev keep : {A : Type 0} → A → A' 'keep x = x' \
        'abbrev apply : (N → N) → N' 'apply f = f z' \
        'abbrev result : N' 'result = keep {A = N} (apply s)' "$@"
}
[[ $(surface_points | ./cedar --surface --nf result) == 's z' ]]
[[ $(surface_points | ./cedar --surface --nf copy) == 'cons {n = z} z nil' ]]
[[ $(surface_points | ./cedar --surface --nf two) == 'cons {n = s z} z (cons {n = z} z nil)' ]]
if surface_points 'bad : V N (s z)' 'bad = cons {other = z} z nil' | ./cedar --surface 2>/dev/null; then exit 1; fi
if surface_points 'bad : V N (s z)' 'bad = cons {n = s z} z nil' | ./cedar --surface 2>/dev/null; then exit 1; fi
if surface_points 'bad : V N (s z)' 'bad = cons z one' | ./cedar --surface 2>/dev/null; then exit 1; fi
# The lambda form can refine its freshly introduced argument.
# Without a written motive, eliminating an outer variable leaves
# the goal constant, even if its name occurs on both sides.
follow_goal() {
    flat_elim 'abbrev id : N → N' 'id z = z' 'id (s k) = s (id k)' \
        'step : (x y : N) → Id N x y → Id N (s x) (s y)' 'step x y refl = refl' \
        'proof : (n : N) → Id N (id n) n' \
        "proof $1 [ z ↦ refl | s (k → h) ↦ step (id k) k h ]"
}
follow_goal '= elim' | ./cedar --surface
follow_goal 'n = elim n as (λ i. Id N (id i) i)' | ./cedar --surface
if follow_goal 'n = elim n' | ./cedar --surface 2>/dev/null; then exit 1; fi
indexed_splits() {
    surface_points 'abbrev size : (n : N) → V N n → N' \
        'size n nil = n' 'size n (cons {m} x xs) = s (size m xs)' \
        'abbrev size-again : {n : N} → V N n → N' \
        'size-again nil = z' 'size-again (cons x xs) = s (size-again xs)' \
        'abbrev measured : N' 'measured = size (s (s z)) two' \
        'abbrev also : N' 'also = size-again two' \
        'abbrev length : {n : N} → V N n → N' \
        'length = elim [ nil ↦ z | cons x (xs → h) ↦ s h ]' \
        'abbrev flat : N' 'flat = length {s (s z)} two' \
        'abbrev cast : (x y : N) → Id N x y → Id N y x' 'cast x y refl = refl' \
        'data Tag : N → Type 0 where' '  tag : (k : N) → Tag k' \
        'abbrev unwrap : (m : N) → Tag m → N' 'unwrap m t = elim t [ tag k ↦ k ]' "$@"
}
for form in measured also flat; do
    [[ $(indexed_splits | ./cedar --surface --nf "$form") == 's (s z)' ]]
done
if indexed_splits 'k : (x : N) → Id N x x → N' 'k x refl = x' | ./cedar --surface 2>/dev/null; then exit 1; fi
if indexed_splits 'bad : (n : N) → V N n → N' 'bad n nil = z' 'bad n (cons {m} a xs) = bad n xs' | ./cedar --surface 2>/dev/null; then exit 1; fi
if indexed_splits 'bad : (n : N) → V N n → N' 'bad n nil = z' 'bad n (cons {m} a xs) = bad z xs' | ./cedar --surface 2>/dev/null; then exit 1; fi
if indexed_splits 'bad : Id N measured z' 'bad = refl' | ./cedar --surface 2>/dev/null; then exit 1; fi
# A constructor result indexed by a field accepts a hypothesis at
# that same index, even if the scrutinee is indexed by a constructor.
fixed_indices() {
    printf '%s\n' 'data N : Type 0 where' '  z : N' '  s : N → N' \
        'data E : N → Type 0 where' '  base : {n : N} → E n' \
        '  loop : {n : N} → E n → E n' '  bind : {n : N} → E (s n) → E n' \
        'f : (k : N) → E (s k) → N' \
        "f k e = elim e [ base ↦ z | loop (x → ih) ↦ ih | bind $1 ↦ z ]"
}
fixed_indices x | ./cedar --surface
if fixed_indices '(x → ih)' | ./cedar --surface 2>/dev/null; then exit 1; fi
nonempty_vectors() {
    surface_points 'abbrev first : (n : N) → V N (s n) → N' \
        'first n (cons x xs) = x' \
        'abbrev tail : (n : N) → V N (s n) → V N n' 'tail n (cons x xs) = xs' \
        'abbrev local : (n : N) → V N (s n) → V N n' \
        'local n v = elim v [ cons _ xs ↦ xs ]' \
        'abbrev again : {n : N} → V N (s n) → N' \
        'again = elim [ cons x xs ↦ x ]' \
        'abbrev answer : V N (s z)' 'answer = tail (s z) two' \
        'abbrev answer2 : V N (s z)' 'answer2 = local (s z) two' \
        'data Fin : N → Type 0 where' \
        '  fz : {n : N} → Fin (s n)' '  fs : {n : N} → Fin n → Fin (s n)' \
        'absurd : Fin z → N' 'absurd = elim [ ]' "$@"
}
for form in answer answer2; do
    [[ $(nonempty_vectors | ./cedar --surface --nf "$form") == 'cons {n = z} z nil' ]]
done
if nonempty_vectors 'bad : Fin (s z) → N' 'bad = elim [ ]' | ./cedar --surface 2>/dev/null; then exit 1; fi
if nonempty_vectors 'bad : (n : N) → V N (s n) → N' 'bad n v = elim v [ nil ↦ z | cons x xs ↦ x ]' | ./cedar --surface 2>/dev/null; then exit 1; fi
if nonempty_vectors 'bad : (n : N) → V N (s n) → V N n' 'bad n (cons x xs) = nil' | ./cedar --surface 2>/dev/null; then exit 1; fi
polymorphic_paths() {
    printf '%s\n' 'data Bit : Type 0 where' '  on off : Bit' \
        'infix 4 ◌≡◌' 'abbrev ◌≡◌ {l} : {A : Type l} → A → A → Type l' \
        '◌≡◌ {A = T} a b = (i : 𝕀) → T [ i = 0 ↦ a | i = 1 ↦ b ]' \
        'abbrev same {k} : {A : Type k} {x : A} → x ≡ x' 'same {x = x} = λ _. x' "$@"
}
polymorphic_paths 'abbrev ok : on ≡ on' 'ok = λ _. on' | ./cedar --surface
if polymorphic_paths 'abbrev bad : on ≡ off' 'bad = λ _. on' | ./cedar --surface 2>/dev/null; then exit 1; fi
polymorphic_paths 'abbrev keep : Bit → Bit' 'keep x = x' \
    'abbrev «use» : (x : Bit) → keep x ≡ x' '«use» x = same' | ./cedar --surface
if polymorphic_paths 'abbrev bad : on ≡ off' 'bad = same' | ./cedar --surface 2>/dev/null; then exit 1; fi
surface_paths() {
    printf '%s\n' 'data Bit : Type 0 where' '  on off : Bit' \
        'abbrev Paths : (A : Type 0) → A → A → Type 0' \
        'Paths A a b = (i : 𝕀) → A [ i = 1 ↦ b | i = 0 ↦ a ]' "$@"
}
surface_paths 'abbrev ok : Paths Bit on on' 'ok = ⟨i⟩ on' | ./cedar --surface
if surface_paths 'abbrev bad : Paths Bit on off' 'bad = ⟨i⟩ on' | ./cedar --surface 2>/dev/null; then exit 1; fi
surface_reject 'data Bit : Type 0 where' '  on : Bit' 'abbrev bad : Type 0' 'bad = (i : 𝕀) → Bit [ i = 0 ↦ on | i = 0 ↦ on ]'
printf '%s\n' 'data N : Type 0 where' '  z : N' 'infix 40 ◌==◌' 'infixr 50 ◌++◌' 'infixl 0 ◌+◌' | ./cedar --surface
surface_reject 'data N : Type 0 where' 'infixl 42949672950 ◌+◌'
surface_reject 'data N : Type 0 where' 'infixl 12ab ◌+◌'
infix_surface() {
    printf '%s\n' 'data N : Type 0 where' '  z : N' '  s : N → N' \
        'infixl 6 ◌+◌ ◌++◌' 'infixr 7 ◌*◌' \
        'abbrev ◌+◌ : N → N → N' 'z + y = y' 's x + y = s (s x)' \
        'abbrev ◌++◌ : N → N → N' 'z ++ y = y' 's x ++ y = s (x ++ y)' \
        'abbrev ◌*◌ : N → N → N' 'x * y = s x' \
        'abbrev left_chain : N' 'left_chain = s z + z + z' \
        'abbrev multi_chain : N' 'multi_chain = z ++ z ++ z' \
        'abbrev recursive_operator : N' 'recursive_operator = s (s z) ++ z' \
        'abbrev right_chain : N' 'right_chain = s z * z * z' \
        'abbrev precedence : N' 'precedence = s z + z * z'
}
[[ $(infix_surface | ./cedar --surface --nf left_chain) == 's (s (s z))' ]]
[[ $(infix_surface | sed 's/infixl 6 /infixl 4294967295 /' | ./cedar --surface --nf left_chain) == 's (s (s z))' ]]
[[ $(infix_surface | ./cedar --surface --nf multi_chain) == 'z' ]]
[[ $(infix_surface | ./cedar --surface --nf recursive_operator) == 's (s z)' ]]
[[ $(infix_surface | ./cedar --surface --nf right_chain) == 's (s z)' ]]
[[ $(infix_surface | ./cedar --surface --nf precedence) == 's (s z)' ]]
if printf '%s\n' 'data N : Type 0 where' 'infixl 4294967296 ◌+◌' | ./cedar --surface 2>/dev/null; then exit 1; fi
if printf '%s\n' 'infixl 6 ◌+◌' 'infixr 6 ◌+◌' | ./cedar --surface 2>/dev/null; then exit 1; fi
surface_add() {
    printf '%s\n' 'data N : Type 0 where' '  z : N' '  s : N → N' \
        'abbrev add : N → N → N' 'add z y = y' "$@"
}
[[ $(surface_add 'add (s x) y = s (add x y)' 'abbrev sum : N' 'sum = add (s z) (s (s z))' | ./cedar --surface --nf sum) == 's (s (s z))' ]]
for bad in 'add (s x) y = add y x' 'add (s x) x = x' 'add (s x) y = add x' 'add (s x) z = x'; do
    rc=0
    surface_add "$bad" | ./cedar --surface 2>/dev/null || rc=$?
    [[ $rc == 1 ]]
done
for bad in 'dbl z = z' 'dbl (s n) = dbl z' 'dbl (s n) = dbl (s n)' 'dbl (s n) = Type 0'; do
    rc=0
    nat_cases 'dbl z = z' "$bad" | ./cedar --surface 2>/dev/null || rc=$?
    [[ $rc == 1 ]]
done
opaque_bit() {
    printf '%s\n' 'data Bit : Type 0 where' '  off on : Bit' 'a : Bit' 'a = on' "$@"
}
[[ $(opaque_bit 'abbrev copy : Bit' 'copy = a' | ./cedar --surface --nf copy) == on ]]
[[ $(opaque_bit | ./cedar --surface --nf a) == on ]]
if opaque_bit 'bad : Path Bit a on' 'bad = ⟨_⟩ on' | ./cedar --surface --nf a 2>/dev/null; then exit 1; fi
opaque_bit 'b : Path Bit a on' 'unfolding a' 'b = ⟨_⟩ on' \
    'c : Path Bit a on' 'unfolding b' 'c = ⟨_⟩ on' | ./cedar --surface
rc=0
opaque_bit 'b : Path Bit a on' 'unfolding a' 'b = ⟨_⟩ on' \
    'c : Path Bit a on' 'c = ⟨_⟩ on' | ./cedar --surface 2>/dev/null || rc=$?
[[ $rc == 1 ]]
idle=$(printf '%s\n' 'axiom A : Type 0' 'b : Type 0' 'unfolding A' 'b = A' \
    'abbrev c : unfold A in Type 0' 'c = A' | ./cedar --surface --allow-axioms)
[[ $idle == *'Conditional on 1 assumptions.'* ]]
surface_reject 'abbrev b : unfold missing in Type 0' 'b = Type 0'
prefix_level() {
    printf '%s\n' 'data N : Type 0 where' '  z : N' \
        'abbrev ident {l} : {A : Type l} → A → A' 'ident x = x' "$@"
}
[[ $(prefix_level 'abbrev result : N' 'result = ident z' | ./cedar --surface --nf result) == z ]]
prefix_level 'abbrev high : Type 0' 'high = ident N' | ./cedar --surface
if prefix_level 'abbrev wrong : Type 0' 'wrong = ident {0} {Type 0} N' | ./cedar --surface 2>/dev/null; then exit 1; fi
apply_level() {
    prefix_level 'abbrev apply {l} : {A B : Type l} → (A → B) → A → B' \
        'apply f x = f x' 'data Bit : Type 0 where' '  yes : Bit' \
        'abbrev flag : N → Bit' 'flag _ = yes' "$@"
}
[[ $(apply_level 'abbrev nested : N' 'nested = ident (apply ident z)' | ./cedar --surface --nf nested) == z ]]
[[ $(apply_level 'abbrev changed : Bit' 'changed = apply flag z' | ./cedar --surface --nf changed) == yes ]]
if apply_level 'abbrev bad : Bit' 'bad = apply flag yes' | ./cedar --surface 2>/dev/null; then exit 1; fi
[[ $(apply_level 'abbrev callback : Bit' 'callback = apply (λ x. flag (ident x)) z' | ./cedar --surface --nf callback) == yes ]]
if apply_level 'abbrev wrong : Bit' 'wrong = apply (λ x. flag x) yes' | ./cedar --surface 2>/dev/null; then exit 1; fi
prefix_level 'abbrev twice {k} : {T : Type k} → (T → T) → T → T' \
    'twice f x = f (f x)' 'abbrev out : N' 'out = twice (λ w. ident (ident w)) z' | ./cedar --surface
[[ $(apply_level 'abbrev captured : Bit → Bit' 'captured b = apply (λ _. ident b) z' \
    'abbrev result : Bit' 'result = captured yes' | ./cedar --surface --nf result) == yes ]]
apply_level 'abbrev applyTwo {l} : {A B : Type l} → (A → A → B) → A → B' \
    'applyTwo f a = f a a' 'abbrev result : Bit' 'result = applyTwo (λ x y. flag (ident y)) z' | ./cedar --surface
later_split() {
    printf '%s\n' 'data Bit : Type 0 where' '  on off : Bit' \
        'abbrev choose : (A : Type 0) → A → A → Bit → A' "$@"
}
[[ $(later_split 'choose A x y on = x' 'choose T u v off = v' \
    'abbrev result : Bit' 'result = choose Bit on off off' | ./cedar --surface --nf result) == off ]]
if later_split 'choose A x y on = x' | ./cedar --surface 2>/dev/null; then exit 1; fi
if later_split 'choose A x y on = x' 'choose A x y on = y' | ./cedar --surface 2>/dev/null; then exit 1; fi
if later_split 'choose A x y on = x' 'choose A x y off = on' | ./cedar --surface 2>/dev/null; then exit 1; fi
fixed_prefix() {
    printf '%s\n' 'data N : Type 0 where' '  z : N' '  s : N → N' \
        'abbrev plus : N → N → N' 'plus a z = a' "$@"
}
[[ $(fixed_prefix 'plus a (s b) = s (plus a b)' 'abbrev value : N' 'value = plus (s z) (s z)' | ./cedar --surface --nf value) == 's (s z)' ]]
[[ $(fixed_prefix 'plus a (s b) = s (plus a b)' 'infixl 6 ◌+◌' 'abbrev ◌+◌ : N → N → N' \
    'a + z = a' 'x + s y = s (x + y)' 'abbrev value : N' 'value = s z + s z' | ./cedar --surface --nf value) == 's (s z)' ]]
# A smaller second argument permits a changing independent first
# argument (matches §11.5). Check the actual value, including shadowing.
for rhs in 'plus b b' 'let a : N = z in plus a b'; do
    [[ $(fixed_prefix "plus a (s b) = $rhs" 'abbrev value : N' \
        'value = plus (s z) (s (s z))' | ./cedar --surface --nf value) == z ]]
done
[[ $(fixed_prefix 'plus a (s b) = s (plus a b)' 'infixl 6 ◌+◌' 'abbrev ◌+◌ : N → N → N' \
    'a + z = a' 'x + s y = y + y' 'abbrev value : N' \
    'value = s z + s (s z)' | ./cedar --surface --nf value) == z ]]
for rhs in 'plus a (s b)' 'plus b a' 'let b : N = s b in plus a b'; do
    if fixed_prefix "plus a (s b) = $rhs" | ./cedar --surface 2>/dev/null; then exit 1; fi
done
if fixed_prefix 'plus a (s b) = s (plus a b)' 'infixl 6 ◌+◌' 'abbrev ◌+◌ : N → N → N' \
    'a + z = a' 'x + s y = y + s y' | ./cedar --surface 2>/dev/null; then exit 1; fi
dependent_call() {
    printf '%s\n' 'data N : Type 0 where' '  z : N' '  s : N → N' \
        'data Pair : N → N → Type 0 where' '  pair : (x y : N) → Pair x y' \
        'abbrev project : (x : N) → Pair x x → N' 'project x p = x' "$@"
}
dependent_call 'abbrev found : (n : N) → Pair n n → N' 'found n p = project _ p' | ./cedar --surface
if dependent_call 'abbrev bad : Pair z (s z) → N' 'bad p = project _ p' | ./cedar --surface 2>/dev/null; then exit 1; fi
if dependent_call 'abbrev bad : N → N' 'bad p = project _ p' | ./cedar --surface 2>/dev/null; then exit 1; fi
dependent_call 'data U {l} : Type 0 where' '  u : U' \
    'abbrev wrap : Type 0 → Type 0' 'wrap A = A' \
    'abbrev get {l} : wrap (U {l}) → N' 'get h = z' \
    'abbrev found : wrap (U {1}) → N' 'found h = get h' | ./cedar --surface
# The opt-in record precedes the ordinary diagnostic and carries a rule.
rc=0
diag=$(printf '%s\n' 'T : Type 00' | ./cedar --diagnostic-tsv 2>&1) || rc=$?
[[ $rc == 1 && $diag == $'@cedar\tParse\t1\tnumber\tT\nline 1: leading zero [T]' ]]
rc=0
diag=$(printf '%s\n' 'T : Type 16777217' | ./cedar --diagnostic-tsv 2>&1) || rc=$?
[[ $rc == 1 && $diag != *$'\tParse\t'* && $diag == *'universe limit [T]' ]]
rc=0
diag=$(printf 'T\t: Type 0\n' | ./cedar --diagnostic-tsv 2>&1) || rc=$?
[[ $rc == 1 && $diag == $'@cedar\tParse\t1\tread_source\t\n'* ]]
# Invalid bytes must not disappear into comments or quoted names.
for bytes in '\x80' '\xc0\xaf' '\xe0\x80\x80' '\xed\xa0\x80' '\xf0\x80\x80\x80' '\xf4\x90\x80\x80' '\xf0\x90'; do
    rc=0
    diag=$(printf '\n-- %b\n' "$bytes" | ./cedar --diagnostic-tsv 2>&1) || rc=$?
    [[ $rc == 1 && $diag == $'@cedar\tParse\t2\tvalidate_source\t\nline 2: invalid UTF-8'* ]]
done
for bytes in '\x7f' '\xc2\xa0' '\xe2\x80\xae' '\xf0\x9d\x85\xb3' '\xd7\x90'; do
    rc=0
    diag=$(printf '{- "%b" -}\n' "$bytes" | ./cedar --diagnostic-tsv 2>&1) || rc=$?
    [[ $rc == 1 && $diag == $'@cedar\tParse\t1\tvalidate_source\t\nline 1: forbidden source character'* ]]
done
{ printf '%s\n' '-- café ∧ 中文 𝔹'; cat examples/basic.antt; } | ./cedar
# Check adjacent errors that arise from the same grammar productions.
typed_failure() {
    local rc=0 diag
    diag=$(./cedar --diagnostic-tsv --allow-axioms < "upstream/antt/fixtures/reject/$1.core.antt" 2>&1) || rc=$?
    [[ $rc == 1 && $diag == "@cedar"$'\t'"$2"$'\t'*$'\t'"$3"$'\nline '* ]]
}
typed_failure hits/PathConstructorInFaceAtNoDimension ConstructorArity D
typed_failure hits/AConstructorAppliedFurtherInAFace InvalidSignature W
typed_failure hits/DimensionInTargetIndex NotStrictlyPositive T
typed_failure hits/DeadFaceTubeTermAsDimension IllSorted W
typed_failure hits/FaceCoercedFromAFieldAsDimension InvalidSignature Ix
typed_failure sealed/ADefinitionHasNoSymbol ExpectedCofibration claim
typed_failure cubical/HcomAtATermThatIsNoType NotKan claim
typed_failure cubical/ALineThatIsATypeAtItsEndsAlone NotKan t
# Equal transparent bodies may shortcut evaluation, but unequal
# arguments still need the ordinary path boundary judgment.
transparent_pair() {
  cat <<EOF
data Bit : Type 0 where
  low : Bit
  high : Bit
left : Bit → Bit
left = λ x. x
right : Bit → Bit
right = λ y. y
a : Bit
a = left (left low)
b : Bit
b = right (right $1)
same : Path Bit a b
same = ⟨_⟩ a
EOF
}
transparent_pair low | ./cedar
rc=0
diagnostic=$(transparent_pair high | ./cedar 2>&1) || rc=$?
test "$rc" = 1
[[ "$diagnostic" == *'path boundary mismatch [same]' ]]
# Exercise the deepest accepted terms under GCC, Clang and sanitizers.
./cedar --allow-axioms < upstream/antt/fixtures/accept/core/ACodomainThatNamesManyArgumentsTwin.core.antt
./cedar --allow-axioms < upstream/antt/fixtures/accept/cubical/ADiagonalDoesNotCaptureALaterEquationTwin.core.antt
./cedar --allow-axioms < upstream/antt/fixtures/accept/kan-data/AFieldThatNamesManyParametersIsComposedByHcomTwin.core.antt
./cedar < upstream/antt/fixtures/accept/core/Church.core.antt
./cedar < upstream/antt/fixtures/accept/evaluation/AClosureOverHundredsOfVariablesKeepsEachTwin.core.antt
./cedar < upstream/antt/fixtures/accept/evaluation/ALongComparisonDiffersAtItsEndTwin.core.antt
./cedar < upstream/antt/fixtures/accept/evaluation/AWideClosureIsMadeWhileItsVariablesAre.core.antt
# Check the exact origin of each error. Payload failures must still
# use their ordinary diagnostics after the annotation check succeeds.
kernel_diagnostic() {
  local rc=0 output
  output=$(./cedar < "upstream/antt/fixtures/reject/$1.core.antt" 2>&1) || rc=$?
  if [[ $rc != 1 || $output != *": $2 [${3:-bad}]" ]]; then
    printf 'diagnostic mismatch for %s: expected %s [%s], exit=%s, got: %s\n' "$1" "$2" "${3:-bad}" "$rc" "$output" >&2
    return 1
  fi
}
./cedar < upstream/antt/fixtures/accept/cubical/ProofLambdaAgainstAFunctionOnTermsTwin.core.antt
kernel_diagnostic cubical/ProofLambdaAgainstAFunctionOnTerms 'wrong binder sort'
./cedar < upstream/antt/fixtures/accept/universe/ABoxAtTheTypeThatItCarries.core.antt
./cedar < upstream/antt/fixtures/accept/universe/AVinAtTheTypeThatItCarries.core.antt
kernel_diagnostic universe/ABoxWhoseEndsMeetAtAnotherType 'type mismatch'
kernel_diagnostic universe/ABoxAtACompositeTypeOfOtherEnds 'expected composite type'
kernel_diagnostic universe/AVinAtAnEndAgainstAVType 'expected V type'
kernel_diagnostic universe/AVinAtAnEndAgainstNoVType 'type mismatch'
kernel_diagnostic sealed/ABoundThatIsFalse 'invalid seal' υc
kernel_diagnostic sealed/ABoundThatNamesItsOwnSymbol 'unknown name' υc
kernel_diagnostic sealed/ABoundWithADisjunction 'invalid seal' υc
kernel_diagnostic sealed/ASymbolDeclaredTwice 'duplicate definition' υa
kernel_diagnostic indexed-families/TcoeIndexArity 'tcoe index arity mismatch'
kernel_diagnostic indexed-families/TcoeWithAnIndexTooMany 'tcoe index arity mismatch'
kernel_diagnostic cubical/OutSOfSomethingInNoSubtype 'expected subtype'
kernel_diagnostic cubical/SubtypeElementAgainstADataType 'expected subtype'
kernel_diagnostic theory/X1ElemAComponentAtTheOtherFacesForm 'expected subtype' claim
./cedar < upstream/antt/fixtures/accept/cubical/UniverseHoldsALineTwin.core.antt
kernel_diagnostic cubical/UniverseHoldsALine 'pretype used as a term'
kernel_diagnostic cubical/DeadTubeHoldsSubtypeLive 'pretype used as a term' t
kernel_diagnostic cubical/DeadTubeHoldsPartialTypeLive 'pretype used as a term' t
kernel_diagnostic sealed/ASymbolUsedAsATerm 'cofibration symbol used as a term' claim
kernel_diagnostic evaluation/ALongComparisonDiffersAtItsEnd 'path boundary mismatch'
# The global may itself reduce to a constructor with a different field.
# Both orientations must fall through to ordinary conversion.
cat > unary.antt <<'ANTT'
data Count : Type 0 where
  start : Count
  next : Count → Count
a : Count
a = start
b : Count
b = next start
forward : Path Count b (next a)
forward = ⟨_⟩ b
reverse : Path Count (next a) b
reverse = ⟨_⟩ next a
ANTT
./cedar < unary.antt
rc=0
msg=$(cat unary.antt - <<'ANTT' | ./cedar 2>&1
wrong : Path Count (next b) b
wrong = ⟨_⟩ next b
ANTT
) || rc=$?
[[ $rc == 1 && $msg == *'path boundary mismatch [wrong]' ]]
./cedar < upstream/antt/fixtures/accept/cubical/SystemOfTypes.core.antt
./cedar < upstream/antt/fixtures/accept/cubical/ACofibrationVariableWhereATermIsWantedTwin.core.antt
./cedar < upstream/antt/fixtures/accept/cubical/ACofibrationWhereATermIsWantedTwin.core.antt
kernel_diagnostic cubical/SystemOfTypesUniverses 'system type mismatch'
kernel_diagnostic cubical/SystemOfTypesOneSort 'system sort mismatch'
kernel_diagnostic cubical/SystemOfTypesWhoseDisjointFacesDifferInSort 'system sort mismatch' t
kernel_diagnostic cubical/ACofibrationVariableWhereATermIsWanted 'cofibration variable used as a term'
kernel_diagnostic cubical/ACofibrationWhereATermIsWanted 'cofibration used as a term'
kernel_diagnostic universe/BoxExtraSide 'box annotation mismatch'
kernel_diagnostic universe/VinAnnotationOtherEquiv 'vin annotation mismatch'
# Run both sides of the face-sensitive examples under each compiler and sanitizers.
for stem in BoxesDifferUnderTheSecondClauseOfASide AnEquationOutlivesItsDimensionAtACoercion; do
  ./cedar < "upstream/antt/fixtures/accept/universe/${stem}Twin.core.antt"
  rc=0
  ./cedar < "upstream/antt/fixtures/reject/universe/${stem}.core.antt" || rc=$?
  test "$rc" = 1
done
./cedar < upstream/antt/fixtures/accept/universe/CompositeDiagonalsUnderHypotheses.core.antt
./cedar < upstream/antt/fixtures/accept/cubical/ExtCongruence.core.antt
./cedar < upstream/antt/fixtures/accept/evaluation/PremisesReadOnAFaceAreMadeThere.core.antt
./cedar < upstream/antt/fixtures/accept/theory/G8AtAnIndexedFamilyWithTwoFacesThatAreFields.core.antt
reject() {
  test "$#" -ge 1
  rc=0
  printf '%s\n' "$@" | ./cedar || rc=$?
  test "$rc" = 1
}
reject 'bad : Type 0' 'bad = Type 0'
reject 'bad : (A : Type 0) → (B : Type 0) → A → B' 'bad A B a = a'
reject 'bad : (A : Type 0) → A' 'bad A = bad A'
reject 'bad : Type 1' 'bad = Type 999999999999999999'
reject 'bad : Type 1' 'bad = Type 0 extra'
reject 'bad : Type 1' 'bad = λ x. x'
reject 'bad : (A : Type 0) → (P : A → Type 0) → (x : A) → (y : A) → P x → P y' 'bad A P x y a = a'
reject 'bad : Type 1' 'bad = Type 0 Type 0'
awk 'BEGIN { for(i=0;i<8000;i++){print "id" i " : (A : Type 0) → A → A";print "id" i " A x = x"} }' | ./cedar
reject 'A : Type 01' 'A = Type 0'
reject $'A :\tType 1' 'A = Type 0'
reject 'bad : Type 0 → Type 0' 'bad = λ x.(x)'
./cedar < examples/nat.antt
reject 'data Bad : Type 0 where' '  make : (Bad → Bad) → Bad'
reject 'data Bad : Type 0 where' '  make : Type 0'
reject "$(head -n5 examples/nat.antt)" 'wrong : (P : N → Type 0) → P z → P (add (s z) (s z))
wrong = λ P x. x'
reject "$(head -n3 examples/nat.antt)" 'broken : N
broken = elim N {0} (λ _. N) z (λ x. x) z'
./cedar < upstream/antt/fixtures/accept/core/ALetInTheTypeOfALet.core.antt
reject 'bad : Type 1' 'bad = let x : Type 0 = Type 0 in Type 0'
reject 'bad : Type 1' 'bad = the (Type 0) (Type 0)'
reject 'data D : Type 0 where' '   a : D
  b : D'
reject 'axiom X : Type 0' 'axiom x : X'
./cedar --allow-axioms < upstream/antt/fixtures/accept/core/ALetIsInferredByItsBody.core.antt
rc=0
printf '%s\n' 'axiom X : Type 0' 'axiom Y : Type 0' 'axiom x : X' 'bad : Y' 'bad = x' | ./cedar --allow-axioms || rc=$?
test "$rc" = 1
./cedar < examples/records.antt
reject 'bad : {A : Type 0; x : A}' 'bad = record {A = Type 0; x = Type 0}'
reject 'bad : {a : Type 1; a : Type 1}' 'bad = record {a = Type 0; a = Type 0}'
reject 'bad : (r : {A : Type 0; x : A}) → r.A' 'bad = λ r. r.A'
./cedar < examples/path.antt
reject "$(head -n3 examples/path.antt)" 'bad : Path Bit low high
bad = ⟨_⟩ low'
reject "$(head -n3 examples/path.antt)" 'bad : Path Bit low high
bad = ⟨_⟩ high'
reject "$(head -n3 examples/path.antt)" 'bad : Path Bit low low
bad = ⟨i⟩ i'
reject "$(head -n5 examples/path.antt)" 'bad : Bit → Bit
bad = λ x. refl Bit low @ x'
printf '%s\n' 'keep : (A : Type 0) (a b : A)' '  → A' 'keep =' '  λ A a b. b' | ./cedar
reject 'bad : (A B : Type 0) (a b : A) → B' 'bad = λ A B a b. b'
./cedar < examples/eta.antt
reject "$(head -n5 examples/eta.antt)" 'swap : (x : Pair) → Path Pair x (record {fst = x.snd; snd = x.fst})
swap = λ x. ⟨_⟩ x'
reject "$(head -n3 examples/eta.antt)" 'swap : (f : Bit → Bit → Bit) → Path (Bit → Bit → Bit) (λ a b. f b a) f
swap = λ f. ⟨_⟩ f'
./cedar < examples/products.antt
reject "$(head -n3 examples/products.antt)" 'bad : (Bit × (Bit × Bit)) → Bit
bad = λ x. x.2'
reject "$(head -n3 examples/products.antt)" 'bad : (a : Bit) × (b : Bit) → Bit
bad = λ _. low'
reject "$(head -n3 examples/products.antt)" 'bad : (A : Type 0) × A → A
bad = λ p. p.1'
./cedar < examples/list.antt
reject "$(head -n6 examples/list.antt)" 'bad : List Bool
bad = cons nil nil'
reject "$(head -n3 examples/list.antt)" 'data List (A : Type 0) : Type 0 where
  nil : List Bool'
reject "$(head -n3 examples/list.antt)" 'data List (A : Type 0) : Type 0 where
  cons : A → List Bool → List A'
reject 'data Large (A : Type 1) : Type 0 where' '  box : A → Large A'
./cedar < examples/line.antt
./cedar < upstream/antt/fixtures/accept/cubical/ALineAppliedAtTwoDimensionsTwin.core.antt
reject "$(head -n3 examples/line.antt)" 'bad : Type 0
bad = (i : 𝕀) → B'
reject "$(head -n3 examples/line.antt)" 'bad : (i : 𝕀) → B
bad = λ i. a'
reject "$(head -n3 examples/line.antt)" 'bad : Ext (i. B) [i = 0 ↦ a | i = 1 ↦ b]
bad = ⟨i⟩ a'
./cedar < examples/square.antt
reject "$(head -n4 examples/square.antt)" 'bad : B
bad = square @ 0'
reject "$(head -n4 examples/square.antt)" 'bad : B
bad = square @ 1 0 0'
reject "$(head -n8 examples/square.antt)" 'bad : (A : Type 0) (p : Ext (i j. A) []) → Path (Ext (i j. A) []) (swap A p) p
bad = λ A p. ⟨_⟩ p'
./cedar < examples/declared.antt
./cedar < upstream/antt/fixtures/accept/cubical/DeclaredRecordFieldIsALineTwin.core.antt
./cedar < upstream/antt/fixtures/accept/cubical/DeclaredRecordParameterIsALineTwin.core.antt
reject 'record Bad : Type 0 where' '  x : Bad'
reject 'record Bad : Type 0 where' '  T : Type 1'
reject 'record Bad (A : Type 0) : Type 0 where' '  A : Type 0'
reject 'record Bad : Type 0 where' $'  x : Type 0\n  x : Type 0'
reject 'record Bad (A : Type 0) : Type 0 where' '  f : (i : 𝕀) → A'
record_types='record P : Type 1 where
  fst : Type 0
  snd : Type 0
record Q : Type 1 where
  fst : Type 0
  snd : Type 0'
printf '%s\n' "$record_types" 'ok : P → P' 'ok = λ q. q' | ./cedar
rc=0
msg=$(printf '%s\n' "$record_types" 'bad : P → Q' 'bad = λ q. q' | ./cedar 2>&1) || rc=$?
test "$rc" = 1
[[ $msg == *': type mismatch [bad]' ]]
reject "$(head -n7 examples/declared.antt)" 'bad : P
bad = record {fst = true}'
reject "$(head -n7 examples/declared.antt)" 'bad : P
bad = record {fst = true; snd = record {fst = true; snd = true}}'
reject "$(head -n7 examples/declared.antt)" 'bad : P → Bool
bad = λ p. p.zzz'
reject "$(head -n14 examples/declared.antt)" 'bad : Box
bad = record {A = Bool; x = record {A = Bool; x = true}}'
./cedar < examples/indexed.antt
./cedar --nf onRefl < upstream/antt/fixtures/accept/indexed-families/IdToPath.core.antt
printf '%s\n' 'data Pair (A B : Type 0) : Type 0 where' '  mk : A → B → Pair A B' 'useMk : (A B : Type 0) → A → B → Pair A B' 'useMk = λ A B a b. mk a b' 'getFst : (A B : Type 0) → Pair A B → A' 'getFst = λ A B p. elim Pair {0} A B (λ q. A) (λ a b. a) p' | ./cedar
reject "$(head -n7 examples/indexed.antt)" 'bad : Vec ℕ (suc zero)
bad = vnil'
reject "$(head -n7 examples/indexed.antt)" 'bad : Vec ℕ (suc (suc zero))
bad = vcons zero zero vnil'
reject "$(head -n10 examples/indexed.antt)" 'bad : (A : Type 0) (a b : A) → Id A a b
bad = λ A a b. refl'
reject 'data M9 (A : Type 0) (B : Type 0) : Type 0 where' '  mk : M9 B A'
reject 'data Pair (A B : Type 0) : Type 0 where' '  mk : A → B → Pair B A'
printf '%s\n' 'data B : Type 0 where' '  t : B' '  f : B' 'data L : Type 0 where' '  nil : L' '  cons : L → B → L' 'tag : L → B' 'tag = λ xs. elim L {0} (λ q. B) t (λ ys b ih. b) xs' | ./cedar
reject 'data Bad : Type 0 where' $'  mk : (xs : Bad) → (ys : xs) → Bad'
reject 'data W : Type 0 where' '  sup : (W → W) → W'
reject 'data Bad (A : Type 0) : Type 0 where' '  mk : A → Bad A A'
./cedar < examples/levels.antt
reject "$(head -n2 examples/levels.antt)" 'bad : PUnit {1, 2}
bad = tt'
reject "$(head -n8 examples/levels.antt)" 'bad : (A : Type 1) (a b : A) → Id {1} A a b → A
bad = λ A a b p. elim Id {1} A a (λ b _. A) a b p'
reject 'data Bad {ℓ ℓ} : Type ℓ where' '  tt : Bad'
reject 'bad : Type ℓ' 'bad = Type 0'
reject 'record Bad {ℓ} : Type ℓ where' '  T : Type (ℓ + 1)'
reject 'data Bad {} : Type 0 where' '  tt : Bad'
reject 'record Bad {} : Type 0 where' '  x : Type 0'
reject 'data Bad {ℓ,} : Type ℓ where' '  tt : Bad'
printf '%s\n' 'data PList {ℓ} (A : Type ℓ) : Type ℓ where' '  pnil : PList {ℓ} A' '  pcons : A → PList {ℓ} A → PList {ℓ} A' 'one : PList {2} (Type 1)' 'one = pcons (Type 0) pnil' | ./cedar
printf '%s\n' 'data N : Type 0 where' '  z : N' '  s : N → N' 'idN : N → N' 'idN = elim N {0} (λ _. N) z (λ _ ih. s ih)' 'idEta : Path (N → N) idN (λ n. elim N {0} (λ _. N) z (λ _ ih. s ih) n)' 'idEta = ⟨_⟩ idN' | ./cedar
printf '%s\n' 'id {α} : (A : Type α) → A → A' 'id = λ A x. x' 'idid : (A : Type 3) → A → A' 'idid = id {4} ((A : Type 3) → A → A) (id {3})' 'data N : Type 0 where' '  z : N' '  s : N → N' 'F {α} : N → Type (α + 1)' 'F = λ n. elim N {α + 2} (λ _. Type (α + 1)) (Type α) (λ k T. T → T) n' 'atOne : F {0} (s z)' 'atOne = λ A. A' | ./cedar
reject 'id {α} : (A : Type α) → A → A' $'id = λ A x. x\nbad : (A : Type 0) → A → A\nbad = id'
reject 'id {α} : (A : Type α) → A → A' $'id = λ A x. x\nbad : (A : Type 0) → A → A\nbad = id {0, 1}'
reject 'bad {} : Type 1' 'bad = Type 0'
reject 'mono : Type 1' $'mono = Type 0\nbad : Type 1\nbad = mono {0}'
reject 'id {α} : Type (α + 1)' $'id = Type α\nbad : Type 1\nbad = (id) {0}'
printf '%s\n' 'data List {α} (A : Type α) : Type α where' '  nil : List A' '  cons : A → List A → List A' 'append {α} : (A : Type α) → List {α} A → List {α} A → List {α} A' 'append = λ A xs ys. elim List {α, α} A (λ _. List {α} A) ys (λ x xs zs. cons x zs) xs' | ./cedar
printf '%s\n' 'data W (S : Type 0) (P : S → Type 0) : Type 0 where' '  sup : (s : S) → (P s → W S P) → W S P' 'iota : (S : Type 0) (P : S → Type 0) (M : W S P → Type 0) (m : (s : S) (f : P s → W S P) → ((p : P s) → M (f p)) → M (sup s f)) (s : S) (f : P s → W S P) (Q : M (sup s f) → Type 0) → Q (elim W {0} S P M m (sup s f)) → Q (m s f (λ p. elim W {0} S P M m (f p)))' 'iota = λ S P M m s f Q q. q' | ./cedar
reject 'data Bad (A : Type 1) : Type 0 where' '  node : (A → Bad A) → Bad A'
reject 'data Bad : Type 0 where' $'  mk : (xs : Bad) → (xs → Bad) → Bad'
printf '%s\n' 'U : Type 0' 'U = {}' 'data D : (C : Type 0) → C → Type 1 where' '  mk : (C : Type 0) → (x : C) → D C x' 'good : (x y : U) → D U y' 'good = λ x y. mk U x' | ./cedar
reject 'data D : (C : Type 0) → C → Type 1 where' $'  mk : (C : Type 0) → (x : C) → D C x\ndata B : Type 0 where\n  t : B\n  f : B\nbad : (x y : B) → D B y\nbad = λ x y. mk B x'
printf '%s\n' 'up {α} : Type (α + 1)' 'up = Type α' 'atMax : Type 16777216' 'atMax = up {16777215}' 'use-β'"'"' : (A : Type 0) → A → A' 'use-β'"'"' = λ A x. x' | ./cedar
reject 'over : Type 16777217 → Type 0' 'over = λ A. (B : Type 0) → B'
# A postfix successor applies to the entire parenthesized join.
printf '%s\n' 'nestedLevel : Type (0 ⊔ ((0 + 1) ⊔ 0) + 1)' 'nestedLevel = Type 1' | ./cedar
reject 'nestedLevel : Type (0 ⊔ ((0 + 1) ⊔ 0) + 1)' 'nestedLevel = Type 2'
nested_level() {
    awk -v n="$1" 'BEGIN {
        printf "tower : Type "
        for(i=0;i<n;i++) printf "("
        printf "1"
        for(i=0;i<n;i++) printf ")"
        print "\ntower = Type 0"
    }'
}
nested_level 640 | ./cedar
rc=0
msg=$(nested_level 641 | ./cedar 2>&1) || rc=$?
[[ $rc == 1 && $msg == *'level nesting limit [tower]' ]]
reject 'missing : Type (0 ⊔ 1' 'missing = Type 0'
# The two presentations of the same large level must convert.
# Keeping the low bits and dropping 2^32 must fail at the final claim.
wide_input=upstream/antt/fixtures/reject/core/LevelsThatDifferBy32Bits.core.antt
sed 's/B0 {0}$/B255 {16777216}/' "$wide_input" | ./cedar
for name in LevelsThatDifferBy32Bits LevelsThatDifferBy32BitsOverAParameter LevelsThatDifferInTheirHighBits LevelsOf33And32Bits; do
    kernel_diagnostic "core/$name" 'type mismatch' t
done
reject 'bad : Type 0' 'bad = 0-1'
printf '%s\n' 'record DepPair (A : Type 0) (B : A → Type 0) : Type 0 where' '  fst : A' '  snd : B fst' 'getSnd : (A : Type 0) (B : A → Type 0) (p : DepPair A B) → B p.fst' 'getSnd = λ A B p. p.snd' | ./cedar
printf '%s\n' 'record One : Type 0 where' 'record Wrap : Type 0 where' '  one : One' 'data N : Type 0 where' '  z : N' '  s : N → N' 'dbl : N → N' 'dbl = λ n. elim N {0} (λ _. N) z (λ _ ih. s (s ih)) n' 'p2 : N → N' 'p2 = λ n. elim N {0} (λ _. N) (s z) (λ _ ih. dbl ih) n' 'eight : N' 'eight = s (s (s (s (s (s (s (s z)))))))' 'tf : N' 'tf = dbl (s (s (s (s eight))))' 'unread : (F : Wrap → Type 0) (h : N → Wrap) → F (h (p2 tf)) → F (h (s (p2 tf)))' 'unread = λ F h u. u' | ./cedar
printf '%s\n' 'data N : Type 0 where' '  z : N' '  s : N → N' 'claim : (g : N → N) (Q : N → Type 0) → let R : Type 0 = {a : N; b : N; p : Path N (g a) (g a)} in (r : R) → Q (r.p @ 0) → Q (g r.a)' 'claim = λ g Q r h. h' | ./cedar
reject 'record One : Type 0 where' $'data B : Type 0 where\n  t : B\n  f : B\nR : Type 0\nR = {u : One; b : B}\nbad : (P : R → Type 0) (x y : R) → P x → P y\nbad = λ P x y p. p'
printf '%s\n' 'data Even | Odd : Type 0 where' '  ezero : Even' '  esuc : Odd → Even' '  osuc : Even → Odd' 'data Bool : Type 0 where' '  true : Bool' '  false : Bool' 'not : Bool → Bool' 'not = λ b. elim Bool {0} (λ _. Bool) false true b' 'oddE : Odd → Bool' 'oddE = λ o. elim Odd {0} (λ _. Bool) (λ _. Bool) true (λ _ ih. not ih) (λ _ ih. not ih) o' 'ok : Path Bool (not (oddE (osuc (esuc (osuc ezero))))) true' 'ok = ⟨_⟩ true' | ./cedar
reject 'data A : Type 0 | B : Type 0 where' '  mk : (B → A) → A'
reject 'data A : Type 0 | A : Type 0 where' '  mk : A'
reject 'data A : Type 0 | B : Type 1 where' '  mk : A'
reject 'data Even | Odd : Type 0 | Third : Type 0 where' '  ezero : Even'
printf '%s\n' 'lhs : (A : 𝕀 → Type 0) (B : (i : 𝕀) → A i → Type 0) (f : (x : A 0) → B 0 x) → (x : A 1) → B 1 x' 'lhs = λ A B f. coe 0 1 (z. (x : A z) → B z x) f' 'rhs : (A : 𝕀 → Type 0) (B : (i : 𝕀) → A i → Type 0) (f : (x : A 0) → B 0 x) → (x : A 1) → B 1 x' 'rhs = λ A B f x. coe 0 1 (z. B z (coe 1 z (z. A z) x)) (f (coe 1 0 (z. A z) x))' 'same : (A : 𝕀 → Type 0) (B : (i : 𝕀) → A i → Type 0) (f : (x : A 0) → B 0 x) → Path ((x : A 1) → B 1 x) (lhs A B f) (rhs A B f)' 'same = λ A B f. ⟨_⟩ lhs A B f' | ./cedar
printf '%s\n' 'data B : Type 0 where' '  t : B' '  f : B' 'hc : B' 'hc = hcom 0 1 B [0 = 0 ↦ z. t] t' 'ok : Path B hc t' 'ok = ⟨_⟩ t' | ./cedar
reject 'data B : Type 0 where' $'  t : B\n  f : B\nbad : B\nbad = hcom 0 1 B [0 = 0 ↦ z. t] f'
reject 'bad : (A : Type 0) → 𝕀' 'bad = λ A. coe 0 1 (_. 𝕀) 0'
reject 'bad : (A : Type 0) → A → A' 'bad = λ A a. hcom 0 1 A [0 = 1 ↦ z. z] a'
reject 'data N : Type 0 where
  z : N
data T : Type 0 | F : N → Type 0 where
  fnil : F z' 'bad : (r s : 𝕀) (t : T) → Path T (coe r s (_. T) t) t
bad = λ (r s : 𝕀) t. ⟨_⟩ t'

# Test both sides of the data field limit, including in sanitizer builds.
wide_data() {
    printf '%s\n' 'data Bit : Type 0 where' '  low : Bit' 'data Many : Type 0 where'
    printf '  pack : '
    for ((i=0;i<$1;i++)); do printf 'Bit → '; done
    printf 'Many\n'
}
wide_params() {
    printf 'data Params ('
    for ((i=0;i<$1;i++)); do printf 'A%d ' "$i"; done
    printf ': Type 0) : Type 0 where\n'
}
# Leave one context slot for the body. Check the outermost variable
# across the full telescope and reject the next binder cleanly.
wide_context() {
    printf 'wide : ('
    for ((i=0;i<$1;i++)); do printf 'A%d ' "$i"; done
    printf ': Type 0) → Type 0\nwide = λ '
    for ((i=0;i<$1;i++)); do printf 'A%d ' "$i"; done
    printf '. A0\n'
}
wide_context 831 | ./cedar
rc=0
wide_context 832 | ./cedar || rc=$?
test "$rc" = 1
wide_params 160 | ./cedar
rc=0
wide_params 161 | ./cedar || rc=$?
test "$rc" = 1
wide_data 128 | ./cedar
rc=0
wide_data 129 | ./cedar || rc=$?
test "$rc" = 1

# Constructor composition preserves the order of fields.
pair_case() {
    cat <<EOF
data Pair (A : Type 0) : Type 0 where
  pair : A → A → Pair A
law : (A : Type 0) (a b : A) (r s : 𝕀) → Path (Pair A) (hcom r s (Pair A) [] (pair a b)) (pair (hcom r s A [] $1) (hcom r s A [] $2))
law = λ A a b (r s : 𝕀). ⟨_⟩ hcom r s (Pair A) [] (pair a b)
EOF
}
pair_case a b | ./cedar
rc=0
pair_case b a | ./cedar || rc=$?
test "$rc" = 1

# An impossible face disappears. A live face cannot disappear in either direction.
tube_case() {
    cat <<EOF
same : (A : Type 0) (a : A) (i : 𝕀) → Path A (hcom 0 1 A [$1] a) (hcom 0 1 A [$2] a)
same = λ A a (i : 𝕀). ⟨_⟩ hcom 0 1 A [$1] a
EOF
}
tube_case 'i = 0 ∧ i = 1 ↦ z. a' '' | ./cedar
tube_case 'i = 0 ∨ i = 1 ↦ z. a' 'i = 1 ↦ z. a | i = 0 ↦ z. a' | ./cedar
for side in left right; do
    face='i = 0 ↦ z. a'
    rc=0
    if test "$side" = left; then
        tube_case "$face" '' | ./cedar || rc=$?
    else
        tube_case '' "$face" | ./cedar || rc=$?
    fi
    test "$rc" = 1
done

# A constructor can be visible only after restricting to each disjunct.
./cedar <<'EOF'
data Wrap (A : Type 0) : Type 0 where
  wrap : A → Wrap A
split : (A : Type 0) (a : A) (p : 𝕀 → A) (i : 𝕀) → Path (Wrap A)
  (hcom 0 1 (Wrap A) [i = 0 ∨ i = 1 ↦ j. [i = 0 ↦ wrap (p j) | i = 1 ↦ wrap (p 0)]] (wrap (p 0)))
  (wrap (hcom 0 1 A [i = 0 ↦ j. p j | i = 1 ↦ j. p 0] (p 0)))
split = λ A a p (i : 𝕀). ⟨_⟩ wrap (hcom 0 1 A [i = 0 ↦ j. p j | i = 1 ↦ j. p 0] (p 0))
EOF

# Empty-type equality is local to the declared type.
./cedar <<'EOF'
data Empty (A : Type 0) : Type 0 where
same : (A : Type 0) (a b : Empty A) → Path (Empty A) a b
same = λ A a b. ⟨_⟩ a
EOF
reject 'data Empty : Type 0 where' 'wrong : (A : Type 0) (x : Empty) (a b : A) → Path A a b
wrong = λ A x a b. ⟨_⟩ a'
reject 'data Bool : Type 0 where
  yes : Bool
  no : Bool' 'wrong : Path Bool yes no
wrong = ⟨_⟩ yes'

# Grouped domains are weakened past each earlier name.
./cedar <<'EOF'
data Indexed (A : Type 0) :
    (x y : A) → Type 0 where
  intro : (a b : A) → Indexed A a b
EOF
rc=0
{
    printf 'data Wide (A : Type 0) : ('
    for ((i=0;i<129;i++)); do printf 'x%d ' "$i"; done
    printf ': A) → Type 0 where\n'
} | ./cedar || rc=$?
test "$rc" = 1

# No boundary gives pointwise transport. A restricted boundary still
# gives a composite even when the chosen coordinate misses every face.
./cedar <<'EOF'
free : (A : 𝕀 → 𝕀 → Type 0) (r s i : 𝕀) (p : Ext (j. A r j) []) →
  Path (A s i) ((coe r s (z. Ext (j. A z j) []) p) @ i) (coe r s (z. A z i) (p @ i))
free = λ A (r s i : 𝕀) p. ⟨_⟩ coe r s (z. A z i) (p @ i)
EOF
reject 'bad : (A : Type 0) (a : A) (p : Ext (i. A) [i = 0 ↦ a]) → Path A ((coe 0 1 (z. Ext (i. A) [i = 0 ↦ a]) p) @ 1) (coe 0 1 (z. A) (p @ 1))' 'bad = λ A a p. ⟨_⟩ coe 0 1 (z. A) (p @ 1)'

./cedar <<'EOF'
outer : (A : Type 0) (a : A) (p : Path A a a) (i : 𝕀) → A → A
outer = λ A a p (i : 𝕀) i. p @ i@1
dom : (A : Type 0) (i : 𝕀) → [i = 0 ↦ A | ⊤ ↦ A] → A
dom = λ A (i : 𝕀) x. x
EOF
reject 'bad : (A : Type 0) (a : A) (p : Path A a a) (i : 𝕀) → A' 'bad = λ A a p (i : 𝕀). p @ i@1'
reject 'bad : (A B : Type 0) (i : 𝕀) → [i = 0 ↦ A | ⊤ ↦ B] → B' 'bad = λ A B (i : 𝕀) x. x'

# The principal may depend on a unit argument. Changing its type to
# an arbitrary type removes the justification for identifying arguments.
path_arg() {
    cat <<EOF
at : (A : Type 0) (a : A) (f : $1 → Path A a a) (x y : $1) (i : 𝕀) → Path A (f x @ i) (f y @ i)
at = λ A a f x y (i : 𝕀). ⟨_⟩ f x @ i
EOF
}
path_arg '{}' | ./cedar
rc=0
path_arg A | ./cedar || rc=$?
test "$rc" = 1

# Regroup abstractions at the expected type. Distinct coordinates
# make reversing or capturing an index observable.
./cedar <<'EOF'
square : (A : Type 0) (f : 𝕀 → 𝕀 → A) → Ext (i j. A) []
square = λ A f. ⟨i⟩ ⟨j⟩ f i j
corner : (A : Type 0) (f : 𝕀 → 𝕀 → A) → Path A (square A f @ 0 1) (f 0 1)
corner = λ A f. ⟨_⟩ f 0 1
nested : (A : Type 0) (f : 𝕀 → 𝕀 → A) → Ext (i. Ext (j. A) []) []
nested = λ A f. ⟨i j⟩ f i j
corner2 : (A : Type 0) (f : 𝕀 → 𝕀 → A) → Path A ((nested A f @ 1) @ 0) (f 1 0)
corner2 = λ A f. ⟨_⟩ f 1 0
EOF
reject 'short : (A : Type 0) (a : A) → Ext (i j. A) []' 'short = λ A a. ⟨i⟩ a'
reject 'long : (A : Type 0) (a : A) → Ext (i. A) []' 'long = λ A a. ⟨i j⟩ a'

# A unit field is irrelevant, the next field is still compared.
./cedar <<'EOF'
data Pack (A : Type 0) : Type 0 where
  pack : {} → A → Pack A
unit : (A : Type 0) (a : A) (x y : {}) → Path (Pack A) (pack x a) (pack y a)
unit = λ A a x y. ⟨_⟩ pack x a
data Two (A : Type 0) : (x : A) (y : A) → Type 0 where
  two : (a b : A) → Two A a b
EOF
reject 'data Pack (A : Type 0) : Type 0 where
  pack : {} → A → Pack A' 'wrong : (A : Type 0) (a b : A) (x y : {}) → Path (Pack A) (pack x a) (pack y b)
wrong = λ A a b x y. ⟨_⟩ pack x a'

# An invalid field must fail before dependent index conversion.
indexed_error() {
    rc=0
    msg=$(./cedar 2>&1 <<EOF
data Bit : Type 0 where
  lo : Bit
  hi : Bit
data Tag : Bit → Type 0 where
  tag : (b : Bit) → Tag b
wrong : Tag lo
wrong = tag $1
EOF
    ) || rc=$?
    test "$rc" = 1
    [[ $msg == *": $2 [wrong]" ]]
}
indexed_error hi 'constructor index mismatch'
indexed_error Bit 'type mismatch'
# A well-formed constructor at the wrong data sort is distinct from
# both an ill-typed field and a wrong index of the right sort.
printf '%s\n' 'data Flag : Type 0 where' '  yes : Flag' 'data Color : Type 0 where' '  red : Color' > sorts.antt
printf '%s\n' 'ok : Flag' 'ok = yes' | cat sorts.antt - | ./cedar
rc=0
msg=$(printf '%s\n' 'bad : Flag' 'bad = red' | cat sorts.antt - | ./cedar 2>&1) || rc=$?
[[ $rc == 1 && $msg == *': expected data type [bad]' ]]

# Normal forms must render successfully, match expected output, and
# reparse as the same type and form. A failed command substitution
# must not pass the equality test.
nf_check() {
    local name=$1 declaration=$2 body=$3 expected=$4 actual replay
    actual=$(printf '%s\n' "$declaration" "$name = $body" | ./cedar --nf "$name")
    test "$actual" = "$expected"
    replay=$(printf '%s\n' "$declaration" "$name = $actual" | ./cedar --nf "$name")
    test "$replay" = "$expected"
}
nf_check depTy 'depTy : (A : Type 0) (P : A → Type 0) → Type 0' \
    'λ A P. (x : A) → P x' 'λ A P. (x : A) → P x'
nf_check shadowTy 'shadowTy : (A : Type 0) (P : A → Type 0) → A → Type 0' \
    'λ A P x. (x : A) → P x' "λ A P x. (x' : A) → P x'"
nf_check depPath 'depPath : (A : 𝕀 → Type 0) → A 0 → A 1 → Type 0' \
    'λ A a b. PathP (j. A j) a b' 'λ A a b. PathP (j. A j) a b'
nf_check arrowTy 'arrowTy : Type 0 → Type 0' \
    'λ A. A → A' 'λ A. A → A'
nf_check constPath 'constPath : (A : Type 0) → A → Type 0' \
    'λ A a. Path A a a' 'λ A a. Path A a a'
nf_check quotedPi 'quotedPi : (A : Type 0) (P : A → Type 0) → Type 0' \
    'λ A P. ("Path" : A) → P "Path"' 'λ A P. ("Path" : A) → P "Path"'
nf_check quotedPath 'quotedPath : (A : 𝕀 → Type 0) → A 0 → A 1 → Type 0' \
    'λ A a b. PathP ("_". A "_") a b' 'λ A a b. PathP ("_". A "_") a b'
nf_check quotedOp 'quotedOp : (A : Type 0) (P : A → Type 0) → Type 0' \
    'λ A P. ("→" : A) → P "→"' 'λ A P. ("→" : A) → P "→"'
nf_check emptyShadow 'emptyShadow : (A : Type 0) (P : A → Type 0) → A → Type 0' \
    'λ A P "". ("" : A) → P ""' 'λ A P "". (x : A) → P x'
./cedar <<'END'
same : (A B : Type 0) (e : Equiv {0} A B) (a : A) (b : B)
  (x : hcom 0 1 (Type 0) [] (PathP (i. V i A B e) a b))
  → hcom 0 1 (Type 0) [] (PathP (i. V i A B e) a b)
same = λ A B e a b x. x
END
row_decl='data One : Type 0 where
  one : One
f : (L : Path (Type 0) {} One) (i : 𝕀) (e : Equiv {0} {} One) → Type 0'
row_nf=$(printf '%s\n' "$row_decl" 'f = λ L (i : 𝕀) e. V i (L @ i) One e' | ./cedar --nf f)
[[ "$row_nf" == *'V i {} One e'* ]]
row_again=$(printf '%s\n' "$row_decl" "f = $row_nf" | ./cedar --nf f)
test "$row_nf" = "$row_again"
# Quoting a global is not optional when the lexer recognizes it as syntax.
quoted_globals='data "Path" : Type 0 where
  "V" : "Path"
data "PathP" : Type 0 where
  "V" : "PathP"'
global_nf_check() {
    local name=$1 declaration=$2 body=$3 actual replay
    actual=$(printf '%s\n' "$quoted_globals" "$declaration" "$name = $body" | ./cedar --nf "$name")
    test "$actual" = "$body"
    replay=$(printf '%s\n' "$quoted_globals" "$declaration" "$name = $actual" | ./cedar --nf "$name")
    test "$replay" = "$body"
}
global_nf_check quotedGlobal 'quotedGlobal : (P : "Path" → Type 0) → Type 0' \
    'λ P. (x : "Path") → P x'
global_nf_check quotedCtor 'quotedCtor : "Path"' '"Path"."V"'
reject 'data Bit : Type 0 where
  low : Bit
  high : Bit' 'bad : PathP (i. Bit) low high
bad = ⟨i⟩ low'

# HU2, generic endpoints with no composite faces. The H tube on r=s
# is essential: without it the proposed result fails the coercion
# identity extent. Use a path check independent of the upstream Sub.
hu2_generic() {
    cat <<EOF
move : (A : 𝕀 → Type 0) (u v k : 𝕀) (m : hcom u k (Type 0) [] (A u)) →
  Path (hcom v k (Type 0) [] (A v))
    (coe u v (x. hcom x k (Type 0) [] (A x)) m)
    (let P : A v = hcom u v (A v) []
       (coe u v (x. A x) (hcom k u (A u) [] (cap u k (A u) [] m))) in
     box v k (A v) [] (hcom v k (A v) [$1] P))
move = λ A (u v k : 𝕀) m. ⟨_⟩ coe u v (x. hcom x k (Type 0) [] (A x)) m
EOF
}
hu2_generic 'u = v ↦ z. hcom k z (A u) [] (cap u k (A u) [] m)' | ./cedar
rc=0
msg=$(hu2_generic '' | ./cedar 2>&1) || rc=$?
test "$rc" = 1
[[ $msg == *': path boundary mismatch [move]' ]]

# A face absent at the source but true at the target requires Q (not
# just transport along the target tube). All other faces are absent.
hu2_new_face() {
    local side=$1
    cat <<EOF
move : (B : 𝕀 → 𝕀 → Type 0) (m : hcom 0 1 (Type 0) [] (B 0 0)) →
  Path (B 1 1)
    (coe 0 1 (x. hcom 0 1 (Type 0) [x = 1 ↦ z. B x z] (B x 0)) m)
    (let P : B 1 0 = hcom 0 1 (B 1 0) []
       (coe 0 1 (x. B x 0) (hcom 1 0 (B 0 0) [] (cap 0 1 (B 0 0) [] m))) in
     $side)
move = λ B m. ⟨_⟩ coe 0 1 (x. hcom 0 1 (Type 0) [x = 1 ↦ z. B x z] (B x 0)) m
EOF
}
hu2_new_face 'hcom 0 1 (B 1 1) [] (coe 0 1 (z. B 1 z) P)' | ./cedar
rc=0
msg=$(hu2_new_face 'coe 0 1 (z. B 1 z) P' | ./cedar 2>&1) || rc=$?
test "$rc" = 1
[[ $msg == *': path boundary mismatch [move]' ]]

# Two overlapping faces, one x-dependent disjunction and one stable
# variable. In the explicit right side, combine the identical tubes
# into one union. The phi universal part is only chi OR psi, never the
# x=0 disjunct. Omitting psi leaves a legal but inequivalent element.
hu2_overlap() {
    cat <<EOF
move : (A : 𝕀 → Type 0) (u v : 𝕀) (χ ψ : 𝔽)
  (m : hcom 0 1 (Type 0) [χ ∨ u = 0 ↦ z. A u | ψ ↦ z. A u] (A u)) →
  Path (hcom 0 1 (Type 0) [χ ∨ v = 0 ↦ z. A v | ψ ↦ z. A v] (A v))
    (coe u v (x. hcom 0 1 (Type 0) [χ ∨ x = 0 ↦ z. A x | ψ ↦ z. A x] (A x)) m)
    (let N : (w z : 𝕀) → [χ ∨ ψ] → A w =
        λ (w z : 𝕀). λ [χ ∨ ψ]. coe 1 z (q. A w) (coe u w (x. A x) m) in
     let O : 𝕀 → A u =
        λ (z : 𝕀). hcom 1 z (A u)
          [(χ ∨ u = 0) ∨ ψ ↦ y. coe y 0 (q. A u) (coe 1 y (q. A u) m)]
          (cap 0 1 (A u) [χ ∨ u = 0 ↦ z. A u | ψ ↦ z. A u] m) in
     let P : A v = hcom u v (A v)
        [$1 ↦ x. coe x v (q. A q) (N x 0 *)]
        (coe u v (x. A x) (O 0)) in
     let Q : (z : 𝕀) → [(χ ∨ v = 0) ∨ ψ] → A v =
        λ (z : 𝕀). λ [(χ ∨ v = 0) ∨ ψ]. hcom 0 z (A v)
          [$1 ↦ y. coe y z (q. A v) (N v y *)
          | u = v ↦ y. coe y z (q. A v) (coe 1 y (q. A v) m)]
          (coe 0 z (q. A v) P) in
     box 0 1 (A v)
       [χ ∨ v = 0 ↦ (z. A v) (Q 1 *) | ψ ↦ (z. A v) (Q 1 *)]
       (hcom 0 1 (A v) [(χ ∨ v = 0) ∨ ψ ↦ y. coe y 0 (q. A v) (Q y *)
                       | u = v ↦ y. O y] P))
move = λ A (u v : 𝕀) (χ ψ : 𝔽) m. ⟨_⟩ coe u v (x. hcom 0 1 (Type 0) [χ ∨ x = 0 ↦ z. A x | ψ ↦ z. A x] (A x)) m
EOF
}
hu2_overlap 'χ ∨ ψ' | ./cedar
rc=0
msg=$(hu2_overlap 'χ' | ./cedar 2>&1) || rc=$?
test "$rc" = 1
[[ $msg == *': path boundary mismatch [move]' ]]

# Reflexivity holds at a free line variable, but the disjunction of its
# two point faces does not. The latter holds at both endpoints only:
# collapsing the line to its far-end tube would be unsound.
hu2_reflexive() {
    cat <<EOF
same : (A : 𝕀 → Type 0) (m : A 1) →
  Path (A 1) (coe 0 1 (x. hcom 0 1 (Type 0) [$1 ↦ z. A z] (A 0)) m)
    (coe 0 1 (x. A 1) m)
same = λ A m. ⟨_⟩ coe 0 1 (x. A 1) m
EOF
}
hu2_reflexive 'x = x' | ./cedar
rc=0
msg=$(hu2_reflexive 'x = 0 ∨ x = 1' | ./cedar 2>&1) || rc=$?
test "$rc" = 1
[[ $msg == *': path boundary mismatch [same]' ]]

# The stored TCOE indices inhabit the source telescope, not the target.
# At the source unit type the independent variables are definitionally
# equal, although the target parameter may be a non-unit type.
tcoe_source() {
    cat <<EOF
data Bit : Type 0 where
  low : Bit
  high : Bit
Unit : Type 0
Unit = {}
data Mark (A : Type 0) : A → Type 0 where
  tag : (a : A) → Mark A a
claim : (L : Path (Type 0) Unit Bit) (a b : Unit) (x y : Mark Unit a) →
  Path (Mark Bit (coe 0 1 (i. L @ i) a))
    (tcoe 0 1 (i. Mark (L @ i)) ⟨a⟩ x)
    (tcoe 0 1 (i. Mark (L @ i)) ⟨b⟩ $1)
claim = λ L a b x y. ⟨_⟩ tcoe 0 1 (i. Mark (L @ i)) ⟨a⟩ x
EOF
}
tcoe_source x | ./cedar
rc=0
msg=$(tcoe_source y | ./cedar 2>&1) || rc=$?
test "$rc" = 1
[[ $msg == *': path boundary mismatch [claim]' ]]

# G7 moves a formal-coercion index line pointwise, then transports
# the principal at the source index. A different source principal
# cannot be identified by transport congruence.
tcoe_fcoe() {
    cat <<EOF
data Mark (A : Type 0) : A → Type 0 where
  tag : (a : A) → Mark A a
claim : (A : 𝕀 → Type 0) (a b : A 0) (q : Path (A 0) a b) (x y : Mark (A 0) a) →
  Path (Mark (A 1) (coe 0 1 (i. A i) b))
    (tcoe 0 1 (i. Mark (A i)) ⟨b⟩ (fcoe 0 1 (j. Mark (A 0) (q @ j)) x))
    (fcoe 0 1 (j. Mark (A 1) (coe 0 1 (i. A i) (q @ j)))
       (tcoe 0 1 (i. Mark (A i)) ⟨a⟩ $1))
claim = λ A a b q x y. ⟨_⟩ tcoe 0 1 (i. Mark (A i)) ⟨b⟩ (fcoe 0 1 (j. Mark (A 0) (q @ j)) x)
EOF
}
tcoe_fcoe x | ./cedar
rc=0
msg=$(tcoe_fcoe y | ./cedar 2>&1) || rc=$?
test "$rc" = 1
[[ $msg == *': path boundary mismatch [claim]' ]]

# E4 holds at the source index even underneath a dimension equality.
# The motive depends on the index only, so the wrong principal control
# has the same expected type but must still fail conversion.
elim_fcoe_source() {
    cat <<EOF
data Mark (A : Type 0) (a : A) : A → Type 0 where
  tag : Mark A a a
claim : (A : Type 0) (a b : A) (q : Path A a b) (P : A → Type 0)
  (m : P a) (x y : Mark A a a) (i : 𝕀) → [i = 0] →
  Path (P b)
    (elim Mark {0} A a (λ z _. P z) m b (fcoe i 1 (j. Mark A a (q @ j)) x))
    (coe i 1 (j. P (q @ j)) (elim Mark {0} A a (λ z _. P z) m a $1))
claim = λ A a b q P m x y (i : 𝕀). λ [i = 0]. ⟨_⟩
  elim Mark {0} A a (λ z _. P z) m b (fcoe i 1 (j. Mark A a (q @ j)) x)
EOF
}
elim_fcoe_source x | ./cedar
rc=0
msg=$(elim_fcoe_source y | ./cedar 2>&1) || rc=$?
test "$rc" = 1
[[ $msg == *': path boundary mismatch [claim]' ]]

# A level-1 family has a dependent parameter and a dependent second
# index. The first source index is a declared unit, so a and b convert;
# therefore p : R 0 a also inhabits R 0 b. Congruence must instantiate
# the previous source index and the declaration's level in R's type.
tcoe_dependent_level() {
    cat <<EOF
record One {u} : Type u where
data Fam {u} (A : Type u) (B : A → Type u) : (a : A) → B a → Type u where
  tag : (a : A) (b : B a) → Fam A B a b
claim : (R : 𝕀 → One {1} → Type 1)
  (a b : One {1}) (p : R 0 a) (x y : Fam {1} (One {1}) (R 0) a p) →
  Path (Fam {1} (One {1}) (R 1) (coe 0 1 (i. One {1}) a)
                    (coe 0 1 (i. R i (coe 0 i (j. One {1}) a)) p))
    (tcoe 0 1 (i. Fam {1} (One {1}) (R i)) ⟨a, p⟩ x)
    (tcoe 0 1 (i. Fam {1} (One {1}) (R i)) ⟨b, p⟩ $1)
claim = λ R a b p x y. ⟨_⟩ tcoe 0 1 (i. Fam {1} (One {1}) (R i)) ⟨a, p⟩ x
EOF
}
tcoe_dependent_level x | ./cedar
rc=0
msg=$(tcoe_dependent_level y | ./cedar 2>&1) || rc=$?
test "$rc" = 1
[[ $msg == *': path boundary mismatch [claim]' ]]

# The equivalence is local to i=0. B must still agree everywhere.
./cedar <<'EOF'
sameV : (A B : Type 0) (e : Equiv {0} A B) (i : 𝕀) →
  V i ([i = 0 ↦ A]) B ([i = 0 ↦ e]) → V i A B e
sameV = λ A B e (i : 𝕀) x. x
EOF
reject 'badV : (A : Type 0) (B : 𝕀 → Type 0) (e : Equiv {0} A (B 0)) (i : 𝕀) →
  V i A (B 0) e → V i A (B i) e' 'badV = λ A B e (i : 𝕀) x. x'
reject 'wrongEquiv : (A B : Type 0) (e f : Equiv {0} A B) (i : 𝕀) →
  V i A B e → V i A B f' 'wrongEquiv = λ A B e f (i : 𝕀) x. x'

# A type projected from a subtype exposes a path only on its face.
./cedar <<'EOF'
left : (A : Type 0) (a b : A) (i : 𝕀) (T : Sub (Type 0) [i = 0 ↦ Path A a b]) (p : out_s T)
  → [i = 0] → Path A (p @ 0) a
left = λ A a b (i : 𝕀) T p. λ [i = 0]. ⟨_⟩ a
EOF
reject 'bad : (A : Type 0) (a b : A) (i : 𝕀) (T : Sub (Type 0) [i = 0 ↦ Path A a b]) (p : out_s T)
  → [i = 0] → Path A (p @ 0) b' 'bad = λ A a b (i : 𝕀) T p. λ [i = 0]. ⟨_⟩ b'

# The expected family in a face must carry both levels, in declaration order.
surface_edge() {
    cat <<EOF
data Bit : Type 0 where
  on : Bit
data Box (A : Type 0) : Type 0 where
  item : A → Box A
  edge : (x : A) (i : 𝕀) → Box A [ i = 0 ↦ item x ]
abbrev result : Box Bit
result = edge $1 0
EOF
}
surface_edge on | ./cedar --surface
surface_edge 'Bit on' | ./cedar --surface
if surface_edge Bit | ./cedar --surface 2>/dev/null; then exit 1; fi

level_face() {
    cat <<EOF
data Loop {u v} (A : Type u) (B : Type v) : Type (u ⊔ v) where
  base : Loop A B
  edge : (i : 𝕀) → Loop A B [i = 0 ↦ base]
  next : (j : 𝕀) → Loop A B [j = 0 ↦ edge {$1} A B j]
EOF
}
level_face 'u, v' | ./cedar
rc=0
level_face 'v, u' | ./cedar || rc=$?
test "$rc" = 1

# Identical cap and extent cannot make distinct live tube bodies equal.
reject 'different : (A : Type 0) (a b : A) (p q : Path A a b) (i : 𝕀) →
  Path A (hcom 0 1 A [i = 0 ↦ j. p @ j] a) (hcom 0 1 A [i = 0 ↦ j. q @ j] a)' 'different = λ A a b p q (i : 𝕀). ⟨_⟩ hcom 0 1 A [i = 0 ↦ j. p @ j] a'
