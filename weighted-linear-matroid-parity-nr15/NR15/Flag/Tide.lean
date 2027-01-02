import NR15.Flag.RibbonOpen
/-! Simultaneous public calendar and physical pullback. At each
axis the pullback stops exactly when that physical pile runs out. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Ordered
open NR53 NR53.Phys NR53.Phys.Drain NR53.Wedge NR53.Wedge.Recover
open NR53.Front Finset Matrix Module NR53.Skew NR53.Skew.Hubs
open NR15.Root.Tags NR15.Tier.Tree
open scoped Classical
variable {F : Type} [Field F] {N : ℕ}
  {p s : Fin N → ℤ} {h : Fin N → Pile F}
  {U H : Type} {D : Skew.Family F (Fin N) U} {R : Hubs D H}
  {P : H → FamilyOut F (Fin N)}
  {L : Type} [DecidableEq L]
  {z : Layer R p s h P} {q : z.Tops → Tagged F (Fin N) L}
  {k : H} {T : Set H} {i : Fin N}


open NR15.Root Submodule
variable {K : Type} {τ : Reprice.Task K N}
    {A : Matrix (Fin N) (Fin N) F} {f : L → K} {pay : L → ℤ}
    {Q : H → Tagged F (Fin N) L}


open NR53.Phys.Bands
variable {x : Cabinet F} {g t : ℕ} {j : Fin N}





open Pale
abbrev Pullback (F : Type) [Field F] (N : ℕ) := ℕ → (Fin N → F) →ₗ[F] (Fin N → F)

structure Tide (x : Cabinet F) (A : Matrix (Fin N) (Fin N) F)
    (τ : Reprice.Task K N) (f : L → K) (pay : L → ℤ) (s : Fin N → ℤ)
    (Y : Publication F N L) (a : Alt A) (E : Pullback F N) (t : ℕ) : Prop where
  step : ∀ g, t ≤ g → (∃ i : Fin N, g < Level.depth x i.val) →
    Passes x A τ f pay s Y (matrixForm a) E g
  stop : ∀ g, t ≤ g → ∀ i : Fin N, Level.depth x i.val ≤ g → E g (axis F i) = axis F i

variable {a : Alt A} {Y Y' : Publication F N L} {E E' : Pullback F N}

theorem Pale.Passes.congr (u : Passes x A τ f pay s Y (matrixForm a) E g)
    (r : Y' g = Y g) (w : Y' (g+1) = Y (g+1))
    (e : E' g = E g) (v : E' (g+1) = E (g+1)) :
    Passes x A τ f pay s Y' (matrixForm a) E' g := by
  obtain ⟨U,H,u,D,R,p,h,P,T,z,q,r₀,x₀,y₀⟩ := u
  exact ⟨U,H,u,D,R,p,h,P,T,z,q,⟨r₀.data,r₀.active,r₀.calendar,r₀.safe,r₀.all,r₀.slice,
    fun i => (congrFun r i).trans (r₀.now i),fun i => (congrFun w i).trans (r₀.next i)⟩,
    by rw [e,v,x₀],by rw [v];exact y₀⟩

theorem Calendar.tide [v : Fintype U] (c : Calendar A τ f pay s R p h P T Q)
    (safe : Safe Q T) (all : ∀ i, R.Broad i → i ∈ T) (b : Slice x t R p h)
    (a : Alt A) :
    ∃ Y E, (∀ i, Y t i = Q (R.ofAxis i)) ∧
      Shadow.Remote (matrixForm a) (E t) R ∧ Tide x A τ f pay s Y a E t := by
  revert v
  induction c generalizing t with
  | @leaf U H D R p h P T m none =>
    intro v
    refine ⟨fun _ i => leafTags R τ f p s (R.ofAxis i),fun _ => LinearMap.id,
      fun _ => rfl,?_,⟨?_,fun _ _ _ _ => rfl⟩⟩
    · obtain ⟨u,v⟩ := m.visible
      have h := (v.base_eq none (fun i j e => m.clean i j ((home_iff _ _ _).mp e))).1
      intro i j n
      exact (matrix_at a i j).trans (congrFun (congrFun h i) j)
    rintro g m ⟨i,z⟩
    have e := b.size i
    rw [none] at e
    omega
  | @panel U H D R p h P T m k z q c ih =>
    intro v
    obtain ⟨u,E,l,f₀,r⟩ := ih (Calendar.lower m c safe)
      (fun i w => all (z.boss i) (broad_parent z i w)) (b.lower m z)
    let y : Publication F N L := fun g i =>
      if g = t then Recover.restore z.split q z.boss P (R.ofAxis i) else u g i
    let X : Pullback F N := fun g => if g = t then (E (t+1)).comp (Shadow.back z) else E g
    have y₀ (i : Fin N) : y t i = Recover.restore z.split q z.boss P (R.ofAxis i) :=
      ite_eq_left rfl
    have y₁ (g : ℕ) (m : t < g) : y g = u g := funext fun i => ite_eq_right m.ne'
    have X₀ : X t = (E (t+1)).comp (Shadow.back z) := ite_eq_left rfl
    have X₁ (g : ℕ) (m : t < g) : X g = E g := ite_eq_right m.ne'
    refine ⟨y,X,y₀,by rw [X₀];exact Shadow.lift f₀,?_,?_⟩
    · intro g d w
      rcases eq_or_lt_of_le d with e|e
      · subst g
        refine ⟨U,H,v,D,R,p,h,P,T,z,q,⟨m,k,c,safe,all,b,y₀,
          fun i => (congrFun (y₁ _ (Nat.lt_succ_self _)) i).trans (l i)⟩,?_,?_⟩
        · rw [X₀,X₁ _ (by omega)]
        rw [X₁ _ (by omega)]
        exact f₀
      exact (r.step g e w).congr (y₁ _ e) (y₁ _ (by omega)) (X₁ _ e) (X₁ _ (by omega))
    intro g d i h₀
    rcases eq_or_lt_of_le d with e|e
    · subst g
      have edge : (h i).2.1 = 0 := (b.size i).trans (Nat.sub_eq_zero_of_le h₀)
      have fix := (untouched z m.saved m.depth edge).2.1
      have side := (Shadow.reverse z).2 (axis F i)
      rw [fix] at side
      rw [X₀,LinearMap.comp_apply,side]
      exact r.stop _ le_rfl _ (Nat.le_succ_of_le h₀)
    rw [X₁ _ e]
    exact r.stop g e i h₀

theorem Tide.walk (b : Tide x A τ f pay s Y a E 0) :
    Walk x A τ f pay s Y (matrixForm a) E :=
  ⟨fun g => b.step g (Nat.zero_le _)⟩

end NR15.Flag.Ordered

