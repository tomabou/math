import FastLDMI.Global.Spiral.Blueprint

/-! # The root program closes over the source code for smaller dimensions -/

open Matrix Finset LDMI LDMI.Check Sum
namespace FastLDMI.Global.Spiral
open Scaling Numeric Numeric.Entry Numeric.Entry.Code Numeric.Dispatch Numeric.Dynamic
  Polar Arbor Tier Tier.Panel Tier.Service Distance Gliding.Numeral Tier.Emit Envelope
  Reduction.Physical
noncomputable section

set_option synthInstance.maxSize 2300
variable {K : Type} [Field K] [DecidableEq K] {m i N M D B n x y r u t A j b : ℕ}
    {p : Bank (rows i) i K} {v : Vouchers} {k : Prices}
    {ε a c : ℝ} {q : Arithmetic ε} {f : ScaleFees}
    {data : Label m i}

open Finder Cache.SizePlan

variable {z : Blueprint ε} {w : Bounds z} {s : Tied.Source K} {active : Bool}


/-- Contiguous physical addresses, terminals first, followed by the two
private blocks. There is no choice of permutation in this layout. -/
def pointOrder (m i : ℕ) : Point m i ≃ Fin (Fintype.card (Point m i)) :=
  ((Equiv.sumCongr (Equiv.refl (Term m i)) finSumFinEquiv).trans finSumFinEquiv).trans
    (finCongr (by simp [Point,Axes,Term]))

theorem pointOrder_value (x : Point m i) :
    (pointOrder m i x).val =
      match x with
      | inl t => t.val
      | inr (inl u) => width m i + u.val
      | inr (inr u) => width m i + (i + u.val) := by
  rcases x with t | u | u <;> rfl

/-- A physical-address lookup reads the corresponding entry in the same
axis that was installed at initialization. -/
theorem pointOrder_axis (x : Point m i) :
    (both m i).indices[(pointOrder m i x).val]? = some x := by
  rw [pointOrder_value]
  rcases x with t | u | u
  · simp [both,Axis.indices,ordinal,List.getElem?_append_left,t.isLt,Term]
  · simp [both,Axis.indices,ordinal,List.getElem?_append_right,List.getElem?_append_left,u.isLt]
  · simp [both,Axis.indices,ordinal,List.getElem?_append_right,List.getElem?_append_left,u.isLt]

theorem pointOrder_inverse (j : Fin (Fintype.card (Point m i))) :
    (both m i).indices[j.val]? = some ((pointOrder m i).symm j) := by
  simpa only [Equiv.apply_symm_apply] using pointOrder_axis ((pointOrder m i).symm j)

def Blueprint.desk (z : Blueprint ε) (m i N : ℕ) (s : Tied.Source K) :
    Platter.Desk (Point m i) K :=
  ⟨z.tied.task _ K (pointOrder m i) N s,z.tied.det _ K (pointOrder m i) N s⟩

def Blueprint.plan (z : Blueprint ε) (m i N : ℕ) (active : Bool) (s : Tied.Source K) :
    Platter.Plan ε (Point m i) K := ⟨both m i,N,active,z.desk m i N s,z.q,z.menu⟩

def Blueprint.root (z : Blueprint ε) (m i N : ℕ) (active : Bool) (s : Tied.Source K)
    (width : ℕ) : Plate.Process (Term m i) (Fin i) K :=
  Platter.procedure
    (Platter.search (z.plan m i N active s) (ordinal _) (ordinal _) z.certified width)

def Bounds.point (w : Bounds z) (active : Bool) : ℕ → ℕ :=
  Platter.price z.q z.constant active fan w.product w.service

def Bands (w : Bounds z) : RatesList :=
  ⟨fan,w.point true,w.pivot,w.energy,annual z.q,levy z.q,w.lift⟩

theorem rates (w : Bounds z) : Charges z.q (Bands w) :=
  ⟨Platter.price_ok z.q z.certified.pos fan_series w.grid w.tie,w.rise,w.funds,
    annual_series z.q,levy_series z.q,w.travel⟩

theorem handles (w : Bounds z) (h : Geometry m i N u data)
    (o : active = true → s.Legal N (Plate.cutoff N) (pitch N) j) :
    Platter.Handles (z.desk m i N s) active N (w.service N) j :=
  fun x => w.tie_ok _ _ (pointOrder m i) N _ _ h.pos (count h) s (o x)

theorem root_charge (w : Bounds z) (h : Geometry m i N u data)
    (o : active = true → s.Legal N (Plate.cutoff N) (pitch N) j) :
    ∃ t, t ≤ w.point active N*Platter.discount N j*N*data.M ∧
      Plate.Verified (z.root m i N active s (Platter.pad active N*N)) data N (fan N) t := by
  let d := z.plan m i N active s
  have v : Platter.Room d (ordinal _) (ordinal i) data.M :=
    ⟨h.size.cover,h.size.height,data.large,h.room_axis,
      (ordinal_len _).le.trans h.terms,(ordinal_len _).le.trans h.pairs⟩
  have b : Platter.Design d data.M (w.product N) (w.service N) j :=
    ⟨v.budget,data.large,v.space,w.grid_ok N,handles w h o⟩
  exact ⟨_,Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
    (Platter.coeff_le d fan w.product w.service j z.constant)),
    Platter.verified z.certified v b (fan N)⟩

end
end FastLDMI.Global.Spiral
