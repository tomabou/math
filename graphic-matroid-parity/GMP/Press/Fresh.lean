import GMP.Press.Reload

/-! # Initializing the reader, including its independent word index -/

namespace GMP.Press

open GMP.Cost GMP.Search GMP.Search.Ordered.Input GMP.Panels UMP.HI
open GMP.Reduction.ArrayCode GMP.Outer GMP.Queries
open GMP.Near.Fixed

variable {n m k c d : ℕ} {G : Instance (Fin n) (Fin m)} {s : UMP.Selection m}
  {t : UMP.HI.State (Node n m) Bit} {a : Frozen.Archive}
  {h : FrozenChart G s t k a} {L : Trail.Library} {U : Plugs.Store}
  {W : Type} {prep : Shelf.ReadWords W} {ask : Shelf.Get W} {w : W}
  {v : Tour.History.Data} {cmd : Kernel.Params}

attribute [local irreducible] FrozenChart.pack
variable {w' : W} {ε : Bool}

variable {L' : Trail.Library} {q : ℕ}


def initial (q c : ℕ) := (242*q+9000) + 242*c + 1

theorem stock_spec (sh : Budget.Shape n m k)
    (line : Change.Lineage G.matrix s t h.code) (service : Indexed q)
    (read : Shelf.WordLaw prep ask c) (named : Routes.Named a.paths t)
    (cert : Shelf.Certified h ask c w v)
    (stored : Plugs.Materialized (k,L,h.pack.1.1) U) :
    let x := Delta.opening h L w v U cmd ε
    let z := stock prep x
    (∃ L' w', Trail.Valid h L' ∧ h.Extracts ask w' c ∧
      z.1 = (x,h.stems L' a.rows v.1.1 w',U)) ∧
      z.2 ≤ initial q c * (m*Time.width n) := by
  let x := Delta.opening h L w v U cmd ε
  obtain ⟨w',eq,cost,kn⟩ := read h named
  have fresh : Delta.additional prep x = ((x,w'),(prep.run a).2) := by
    have archive : Delta.chart x = a := rfl
    simp only [Delta.additional,archive,eq]
    rfl
  have ready : Shelf.Certified h ask c w' v :=
    ⟨kn,cert.roots,cert.first,cert.size,cert.dates⟩
  obtain ⟨valid,ok,fee⟩ := data_spec (w := w) (cmd := cmd) (ε := ε) sh line service cert.size stored
  refine ⟨⟨(data x).1.1,w',valid,ready.extracts,?_⟩,?_⟩
  · change (data x).1.2 = _ at ok
    change (stock prep x).1 = _
    simp only [stock,Reduction.ArrayCode.keep,Cost.bind,Cost.frame,fresh,join,ok]
    rfl
  change (data x).2 + ((Delta.additional prep x).2) + 1 ≤ _
  change (data x).2 ≤ _ at fee
  rw [fresh,initial,Nat.add_mul,Nat.add_mul,one_mul]
  have active := sh.prepare c
  rw [add_comm 1,add_comm 1] at active
  have enough := cost.trans active
  have := Nat.mul_pos sh.pairs (Time.width_pos sh.vertices)
  omega

end GMP.Press
