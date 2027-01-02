import NR15.Flag.RibbonFlow

/-! Identity carry plus one pivot update satisfies the complete
order and charge laws. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Ribbon
open NR53 NR15.Run NR15.Root.Flag Numerical Finset
open NR15.Flag.Ordered Bundle Script
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F]
    {n m i j l k h a b w u v r t o : ℕ} {e : Bool} {δ : ℝ}
    {ι : Type*} {T : ι → ℝ}
    {U V : Bundle.Packet}

open NR15.Flag.Rotor
variable {d : Bundle.Fringe.Input}

variable {x : Ribbon.Input F}
    (g : Set.InjOn (name x.1.1) (range (Bundle.count x.1.1)))
    (below : ∀ i < Bundle.count x.1.1, name x.1.1 i < n)
    (prev : x.1.1 = Fringe.old d) (lim : n ≤ Fringe.base d)
    (post : Set.InjOn (name (Fringe.finish d)) (range (Bundle.count (Fringe.finish d))))


include g in
theorem rate (h : located x.1.1 x.1.2 i j) :
    Rotor.rate (make x) i = Bundle.price x.1.1 j := by
  change Roster.rate (board (F:=F) (view x.1)) (keys (view x.1) i) = _
  rw [(reads (F:=F) (P:=x.1) g h).1]
  exact fee (P:=x.1) g h

include g below prev lim post in
theorem law :
    Rotor.Law (make x) x.1.1 (Fringe.finish d) x.1.2 n (1+Fringe.additions d x.1.2) := by
  have f : Flow x.1.1 (Fringe.old d) x.1.2 n (make x).1 := by
    rw [← prev]; exact flow (P:=x.1) g below
  have c : Charge (Fringe.old d) x.1.2 n (make x).1 1 := by
    rw [← prev]; exact bound (P:=x.1) below
  refine ⟨Fringe.flow f lim,Fringe.charge c,post,?_,
    fun _ _ _ m => rate g m,⟨Fringe.stop d - Fringe.start d,?_⟩,?_⟩
  · change Query.charge (probe F x.2.1) ≤ _
    rw [charge]; simp
  · intro i j p a
    rcases Fringe.split a with ⟨_,_,rfl⟩|⟨k,rfl,t⟩
    · have l := (f.after _ p).2
      omega
    rw [(Fringe.right t.1).2.2.1]
    have q : located x.1.1 x.1.2 i k := by rw [prev]; exact t
    rw [rate g q,prev]; omega
  intro m h t y i a j b k u₀ _ _ v p
  exact fun _ => p

end NR15.Flag.Ribbon

