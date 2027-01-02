import NR15.Flag.FrameDrain
import NR15.Flag.OrderedRatedCalendar
import NR15.Tier.FoldPanel

/-! Freeze the logical peeling calendar in a depth-indexed table of
tags. This table is a witness only. It is never supplied to a program. -/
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




abbrev Publication (F : Type) [Field F] (N : ℕ) (L : Type) :=
  ℕ → Fin N → Tagged F (Fin N) L

structure Release (x : Cabinet F) (A : Matrix (Fin N) (Fin N) F)
    (τ : Reprice.Task K N) (f : L → K) (pay : L → ℤ)
    (y : Publication F N L) (g : ℕ) (T : Set H)
    (z : Layer R p s h P) (q : z.Tops → Tagged F (Fin N) L) : Prop where
  data : Data A τ f pay R p s h P T
  active : ∃ i, (h i).2.1 ≠ 0
  calendar : Calendar A τ f pay s z.hubs (Drain.before R p h) z.pile z.parts (z.boss ⁻¹' T) q
  safe : Safe (Recover.restore z.split q z.boss P) T
  all : ∀ i, R.Broad i → i ∈ T
  slice : Slice x g R p h
  now : ∀ i, y g i = Recover.restore z.split q z.boss P (R.ofAxis i)
  next : ∀ i, y (g+1) i = q (z.hubs.ofAxis i)

def Issued (x : Cabinet F) (A : Matrix (Fin N) (Fin N) F)
    (τ : Reprice.Task K N) (f : L → K) (pay : L → ℤ) (s : Fin N → ℤ)
    (y : Publication F N L) (g : ℕ) :=
  ∃ (U H : Type) (_ : Fintype U) (D : Skew.Family F (Fin N) U)
    (R : Hubs D H) (p : Fin N → ℤ) (h : Fin N → Pile F)
    (P : H → FamilyOut F (Fin N)) (T : Set H)
    (z : Layer R p s h P) (q : z.Tops → Tagged F (Fin N) L),
    Release x A τ f pay y g T z q

variable {y y' : Publication F N L}

theorem Issued.congr (a : Issued x A τ f pay s y g)
    (l : y' g = y g) (m : y' (g+1) = y (g+1)) :
    Issued x A τ f pay s y' g := by
  obtain ⟨U,H,v,D,R,p,h,P,T,z,q,u⟩ := a
  exact ⟨U,H,v,D,R,p,h,P,T,z,q,u.data,u.active,u.calendar,u.safe,u.all,u.slice,
    fun i => (congrFun l i).trans (u.now i),fun i => (congrFun m i).trans (u.next i)⟩

def Begins (x : Cabinet F) (A : Matrix (Fin N) (Fin N) F)
    (τ : Reprice.Task K N) (f : L → K) (pay : L → ℤ) (s : Fin N → ℤ)
    (y : Publication F N L) (t : ℕ) :=
  ∀ g, t ≤ g → (∃ i : Fin N, g < Level.depth x i.val) → Issued x A τ f pay s y g

theorem broad_parent (z : Layer R p s h P) (i : z.Tops) (w : z.hubs.Broad i) :
    R.Broad (z.boss i) := by
  refine ⟨lift_wide (T:={j | z.hubs.ofAxis j = i}) w.two (z.hubs.own _) ?_ _⟩
  intro j e
  exact (z.belongs j).symm.trans (congrArg z.boss e)

theorem Calendar.publish [v : Fintype U] (c : Calendar A τ f pay s R p h P T Q)
    (safe : Safe Q T) (all : ∀ i, R.Broad i → i ∈ T) (b : Slice x t R p h) :
    ∃ y : Publication F N L, (∀ i, y t i = Q (R.ofAxis i)) ∧ Begins x A τ f pay s y t := by
  revert v
  induction c generalizing t with
  | @leaf U H D R p h P T a none =>
    intro v
    refine ⟨fun _ i => leafTags R τ f p s (R.ofAxis i),fun i => rfl,?_⟩
    rintro g m ⟨i,z⟩
    have e := b.size i
    rw [none] at e
    omega
  | @panel U H D R p h P T a k z q c ih =>
    intro v
    obtain ⟨u,l,r⟩ := ih (Calendar.lower a c safe) (fun i w => all (z.boss i) (broad_parent z i w)) (b.lower a z)
    let y : Publication F N L := fun g i =>
      if g = t then Recover.restore z.split q z.boss P (R.ofAxis i) else u g i
    have y₀ (i : Fin N) : y t i = Recover.restore z.split q z.boss P (R.ofAxis i) :=
      ite_eq_left rfl
    have y₁ (g : ℕ) (m : t < g) : y g = u g := funext fun i => ite_eq_right m.ne'
    refine ⟨y,y₀,?_⟩
    intro g m w
    rcases eq_or_lt_of_le m with e|e
    · subst g
      exact ⟨U,H,v,D,R,p,h,P,T,z,q,a,k,c,safe,all,b,y₀,
        fun i => (congrFun (y₁ _ (Nat.lt_succ_self _)) i).trans (l i)⟩
    exact (r g e w).congr (y₁ g e) (y₁ _ (by omega))

end NR15.Flag.Ordered


