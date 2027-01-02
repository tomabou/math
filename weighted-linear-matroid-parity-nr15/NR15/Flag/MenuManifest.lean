import NR15.Flag.MenuOffers
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Aux.Station.Menu
open NR53 NR15.Run NR15.Root.DNS NR15.Flag.Numerical Finset Module
open NR15.Flag.Ordered Bundle Crossing Weave Sluice
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {N : ℕ}
    {i j k l n m o p t r h K L u M : ℕ} {δ : ℝ}
    {ι : Type} {T : ι → ℝ}
    {s : Fin N → ℤ} {uid : Fin N → ℕ}
    {c back : Bool}

variable {A : ℕ → Node F N} {D : ℕ → Stroke F N}
    {B C : Node F N} {e : Stroke F N} {P : Page F}
    {x : Lace.Source F} {z : Script F} {W : Mem (Page F)}


variable (p₀ : Presents s uid n A D W) (r₀ : Requests W o x z)
    (u₀ : o + Sluice.depth x.1.1 ≤ n)
include p₀ r₀ u₀

theorem Requests.writes (w : j < z.1.1)
    (m : i ∈ Tile.names (select (W (o+j)) (Sluice.back x.1.1) x.1.2.1 (decide (j=0)))) :
    Lace.writes x i ((W (o+j)).2 i) := by
  unfold Lace.writes
  rw [r₀.list]
  rw [← r₀.page w] at m
  refine ⟨mem.mpr ⟨j,w,m⟩,?_⟩
  rw [← r₀.atTime j w]
  apply placed w m
  intro k h q
  rw [r₀.page h] at q
  rw [r₀.page w] at m
  have e := r₀.range u₀ w
  have f := r₀.range u₀ h
  exact Nat.add_left_cancel (p₀.unique _ e _ f _ ((p₀.single _ e).subset m)
    ((p₀.single _ f).subset q))

theorem Requests.manifest : Manifest s uid A D o x := by
  constructor
  · intro t y i a l v r
    have g := y.2.trans_le u₀
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le y.1
    have h : j < z.1.1 := by rw [r₀.len];exact Nat.lt_of_add_lt_add_left y.2
    obtain ⟨h₁,h₂⟩ := (p₀.single _ g).links (Sluice.back x.1.1) _ (decide (j=0)) _ _ l v
      (r.imp_left (fun e => decide_eq_true (by omega)))
    rw [← h₂]
    exact Requests.writes p₀ r₀ u₀ h h₁
  · intro b c t y i item a d l r w
    have g := y.2.trans_le u₀
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le y.1
    have h : j < z.1.1 := by rw [r₀.len];exact Nat.lt_of_add_lt_add_left y.2
    obtain ⟨h₁,h₂⟩ := (p₀.single _ g).pairs (decide (j=0)) _ _ _ _ _ _ w
    rw [← h₂]
    exact Requests.writes p₀ r₀ u₀ h (by rw [b,c];exact h₁)
  intro i m
  rw [r₀.list] at m
  obtain ⟨j,h,b⟩ := mem.mp m
  rw [r₀.page h] at b
  have f := (p₀.single _ (r₀.range u₀ h)).origin _ _ _ _ b
  rw [r₀.len] at h
  refine ⟨o+j,⟨by omega,by omega⟩,?_⟩
  rcases f with ⟨a,w,r⟩|⟨b,_,r⟩
  · exact .inl ⟨a,w,r.imp_left (fun e => by rw [of_decide_eq_true e,Nat.add_zero])⟩
  exact .inr ⟨b,r⟩

end NR15.Flag.Aux.Station.Menu

