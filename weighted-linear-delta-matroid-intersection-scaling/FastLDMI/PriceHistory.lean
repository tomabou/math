import FastLDMI.Audit.History.Source
import FastLDMI.Audit.History.Envelope
import FastLDMI.Audit.History.Marked

/-!
# Price estimates across scaling calls

`FastLDMI.Audit.History.skew` relates the original integer input, output and
clock of the skew reduction to a unique checked price history of its
optimizer. `History.native` is the corresponding raw optimizer statement.
`History.unlabelled` projects every recorded command to the actual handler
with unchanged request, ticks and displacement statistic.

`History.Checked.uniform` and `History.digits` give common magnitude and bit
estimates across all pages. The bounds depend on dimension, maximum absolute
input weight **and** total displacement of the recorded commands. They need
no upper bound on that displacement as a premise. They are not an input-only
bound or a restriction on arithmetic word size. See PriceHistory.md.
-/
