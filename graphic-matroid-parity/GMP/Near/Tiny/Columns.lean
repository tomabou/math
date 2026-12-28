import GMP.Near.Tiny.Parity

/-!
# Matching the two four-token virtual probes to the tour
-/

namespace GMP.Near.Tiny

open GMP.Queries.Digit

private theorem reverse_sum (a b c d e f g h : Bit) :
    h+(g+(f+(e+(d+(c+(b+(a+0))))))) = a+(b+(c+(d+(e+(f+(g+(h+0))))))) := by ac_rfl

theorem ThirtyTwo.value {f rev r c} (h : ThirtyTwo f rev r c) :
    val (parity f 32) = Short.raw rev r c := by
  change val (parity f ((7+1)*4)) = _
  rw [h.group 7 (by decide),h.group 6 (by decide),h.group 5 (by decide),
    h.group 4 (by decide),h.group 3 (by decide),h.group 2 (by decide),
    h.group 1 (by decide),h.group 0 (by decide)]
  let t := Tour.test rev id (Short.four r)
  exact reverse_sum (t c.1.1) (t c.1.2.1) (t c.1.2.2.1) (t c.1.2.2.2)
    (t c.2.1) (t c.2.2.1) (t c.2.2.2.1) (t c.2.2.2.2)

theorem ThirtyTwo.result {f rev r c} (h : ThirtyTwo f rev r c) :
    parity f 32 = Short.rawBit rev r c := by
  rw [Short.rawBit,← h.value]
  cases parity f 32 <;> simp [val]

end GMP.Near.Tiny
