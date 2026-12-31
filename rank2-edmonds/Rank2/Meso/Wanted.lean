import Rank2.Meso.Locations

/-! Cache routing. Compute the old and new sets, and collect exactly the
new column addresses. This list is supplied to the numerical refresh
procedure. A single bitmap test then decides the source of each cell. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Meso.Cache
open Code Run Finset Large

variable {J K : Type} [Fintype J] [DecidableEq J]
  [Field K] [DecidableEq K] {W U : Wire} {x : W K} {h : K → ℕ}
  {w t b : ℕ} {e f : Finset J} {a c : Marks J}

abbrev Marked (W : Wire) (J : Type) := Both W (Both (Table J Flag) (Table J Flag))

def newly (j : J) : Code (Marked W J) Flag :=
  Tests.both (.atIdx (.seq .snd .snd) j) (Tests.neg (.atIdx (.seq .snd .fst) j))

def wanted (W : Wire) (J : Type) [Fintype J] [DecidableEq J] :
    Flow (Marked W J) (Marked W J) (Finset J) :=
  (Flow.collect newly).map List.toFinset

theorem wanted_ok (x : W K) (h : K → ℕ) (e f : Finset J) :
    Flow.Holds (wanted W J) h (x,PutMask.bits e,PutMask.bits f)
      (x,PutMask.bits e,PutMask.bits f) (f \ e) (Fintype.card J*10) 0 := by
  let z := (x,PutMask.bits e,PutMask.bits f)
  have he : Meets ((Code.seq .snd .fst : Code (Marked W J) _).run h z)
      (PutMask.bits e) 0 0 := ⟨rfl,le_rfl,le_rfl⟩
  have hf : Meets ((Code.seq .snd .snd : Code (Marked W J) _).run h z)
      (PutMask.bits f) 0 0 := ⟨rfl,le_rfl,le_rfl⟩
  have hm (j : J) : Tests (newly j) h z (j ∈ f \ e) 8 0 :=
    ((PutMask.read_ok hf j).and (PutMask.read_ok he j).not).iff mem_sdiff.symm
  have hh := (Flow.collect_spec hm).map List.toFinset
  rw [Flow.order_finset] at hh
  exact hh

def withDemand (a c : Marks J) (p : Finset J → Code (Marked W J) U) :
    Code W U :=
  .keep (.pair a.make c.make) ((wanted W J).route p)

theorem withDemand_ok (ha : a.For e w) (hc : c.For f w)
    (hj : Fintype.card J ≤ w) {p : Finset J → Code (Marked W J) U} {y : U K}
    (hp : Meets ((p (f \ e)).run h (x,PutMask.bits e,PutMask.bits f)) y t b) :
    Meets ((withDemand a c p).run h x) y (22*w+t) b := by
  have hh := (wanted_ok x h e f).route (f := p) hp
  exact (Code.keep_meets (Code.pair_meets (ha h x) (hc h x)) hh).weaken
    (by omega) (by omega)

end Rank2.Meso.Cache
