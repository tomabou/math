import NR15.Flag.CrossJoin
/-! A phase keeps closed input names available at the output.
For a pale phase its new fringe is preloaded on the forward pass.
A heavy phase writes those names from its residual circuit. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Aux.Crossing
open NR53 NR15.Run NR15.Flag.Numerical Finset
open NR15.Flag.Aux.Pulse NR15.Flag.Dyad
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F]
    {i j k l n m o p t : ℕ} {back c : Bool} {δ : ℝ}
    {ι : Type} {T : ι → ℝ}

variable {d : Mem (Event F)} {S U : Set ℕ} {P Q R : Claim F}
    {G H M : Mem F}



def sees (X : Set ℕ) (a : Mem F) (G : Mem F) :=
  ∀ i ∈ X, G i = a i

def patch (X : Set ℕ) (a G : Mem F) : Mem F := fun i => if i ∈ X then a i else G i

variable {X Y : Set ℕ} {a b : Mem F}
theorem hold.mono (e : hold S G H) (p : S ⊆ U) : hold U G H :=
  fun i h => e i (mt (@p i) h)

theorem hold.symm (e : hold S G H) : hold S H G := fun i h => (e i h).symm

theorem hold.preserve (e : hold S G H) (p : Disjoint S X) (u : sees X a G) : sees X a H :=
  fun i h => (e i fun q => Set.disjoint_left.mp p q h).symm.trans (u i h)

theorem untouched (S : Set ℕ) (a G : Mem F) : hold S G (patch S a G) :=
  fun _ h => (ite_eq_right h).symm

theorem kept (e : sees (X \ S) a G) : sees X a (patch S a G) := by
  intro i h
  by_cases y : i ∈ S
  · exact ite_eq_left y
  exact (ite_eq_right y).trans (e _ ⟨h,y⟩)

def carries (X Y S : Set ℕ) (a b : Mem F) (R : Claim F) : Claim F :=
  fun G => sees X a G ∧ sees (Y \ S) b G ∧ R G

def stores (X Y : Set ℕ) (a b : Mem F) (R : Claim F) : Claim F :=
  fun H => sees Y b H ∧ sees (X \ Y) a H ∧ R H

def affected (back : Bool) (X Y S : Set ℕ) := beginAt back S (X ∩ Y)

theorem phase (z : X ∩ Y ⊆ S) (w : S ⊆ Y)
    (e : ∀ G H, hold S G H → R G → R H)
    (v : ∀ G H, sees X a G → sees Y b H → R G → hold (affected back X Y S) G H →
      Step (reel (d o) c) l back G H) :
    Pass d o 1 c l back S (carries X Y S a b R) (stores X Y a b R) := by
  apply Pass.one
  cases back
  · intro G h
    change carries X Y S a b R G at h
    have p := untouched S b G
    have u := kept h.2.1
    have m : sees (X \ Y) a (patch S b G) := by
      intro i f
      exact (p _ (mt (@w i) f.2)).symm.trans (h.1 _ f.1)
    exact ⟨_,⟨u,m,e _ _ p h.2.2⟩,p,v _ _ h.1 u h.2.2 p⟩
  intro H h
  change stores X Y a b R H at h
  have p := untouched (X ∩ Y) a H
  have u : sees X a (patch (X ∩ Y) a H) := by
    apply kept
    exact fun i f => h.2.1 i ⟨f.1,fun q => f.2 ⟨f.1,q⟩⟩
  have m : sees (Y \ S) b (patch (X ∩ Y) a H) :=
    fun i f => (p.mono z _ f.2).symm.trans (h.1 _ f.1)
  have q := e _ _ (p.mono z) h.2.2
  exact ⟨_,⟨u,m,q⟩,p.mono z,v _ _ u h.1 q p.symm⟩

end NR15.Flag.Aux.Crossing

