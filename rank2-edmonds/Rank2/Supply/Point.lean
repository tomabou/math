import Rank2.Supply.Poly
/-! Height of the original solution and of the two query indices. -/

set_option autoImplicit false
noncomputable section
namespace Rank2
open Polynomial
variable {α : Type} {L m d h k b q t : α → ℕ}


namespace Local.Improve
open History

theorem ppoint (c : Pack) (hd : Poly L d) (hq : Poly L q) (hh : Poly L h) :
    Poly L (fun i => Lens.pointH c.point c.align (d i) (q i) c.G (h i)) :=
  hh.larger (Reach.presolve _ _ _ hd hq hh)

theorem pread (c : Pack) (hd : Poly L d) (hq : Poly L q) (hh : Poly L h) :
    Poly L (fun i => c.readH (d i) (q i) (h i)) :=
  hh.add (Poly.eval _ ((hh.add hd).add hq))

theorem pindex (c : Pack) (hd : Poly L d) (hq : Poly L q) (hh : Poly L h) :
    Poly L (fun i => c.indexH (d i) (q i) (h i)) := by
  have h₃ := Poly.const L 3
  exact (pread c hd hq hh).add ((hh.add ((hh.add hh).add h₃)).add h₃)

theorem pround (c : Pack) (hd : Poly L d) (hm : Poly L m) (hk : Poly L k) (hb : Poly L b) :
    Poly L (fun i => c.roundH (d i) (m i) (k i) (b i)) := by
  have hs := pindex c hd (hk.exponent 2) hb
  exact (((ppoint c hd (hk.exponent 2) hb).add (pbump _ hm hs)).add (pcheck hs)).add
    (pcollide hm hk hb)

theorem ploop (c : Pack) (hd : Poly L d) (hm : Poly L m) (hk : Poly L k) (hh : Poly L h) :
    Poly L (fun i => c.loopH (d i) (m i) (k i) (h i)) := by
  have hu := pbump c.labels hm hh
  have hr := hu.add (Poly.eval c.ledger ((hu.add hd).add (pslots hk)))
  have hb := hr.add (pcap hm hr)
  exact ((pround c hd hm hk hb).add (hu.larger (ptax hm hr))).add
    ((Poly.const L 64).mul (hr.add (Poly.const L 1)))

theorem ppeak (c : Pack) (hd : Poly L d) (hm : Poly L m) (hk : Poly L k) (hh : Poly L h) :
    Poly L (fun i => c.peak (d i) (m i) (k i) (h i)) := by
  have hi := pcheck (pread c hd (pslots hk) hh)
  have ht := ppoint c hd (pslots hk) hh
  exact (ploop c hd hm hk hh).add ((Poly.const L 2).larger (hi.larger ht))

end Local.Improve
end Rank2

