# Accessibility

Cedar is currently a command-line project, not a graphical application. This document describes design expectations, not an accessibility certification.

- Preserve keyboard-only operation using standard shell input and output.
- Keep actionable diagnostics in plain text and meaningful exit codes; do not rely on colour, animation, terminal width or screenshots alone.
- Provide short, copyable commands and textual descriptions for examples and any future diagrams.
- Prefer descriptive link text, logical Markdown headings, and small reproducible fixtures.
- For future interactive surfaces, include keyboard navigation, visible focus and assistive-technology checks before claiming support.

Report an accessibility barrier using the accessibility issue form, including your terminal or assistive technology, input, observed barrier and desired result. Sharing personal disability or medical information is never required. Security-sensitive barriers should be reported privately under [SECURITY.md](SECURITY.md).
