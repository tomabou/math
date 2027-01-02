import NR15.Flag.TinyComp

/-! Direct numerical initialization for a two-axis node,
with arbitrary height and hub. -/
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


namespace Duplex
variable {j : Fin N} {d : L} {Y : Channel F (Fin N)} {B : Finset L}
    [Fintype U] (c : Calendar A τ f pay s R p h P T Q)
    (u : Safe Q T) (m : k ∈ T) (a : Paired R k i) (w : τ.name i = f d)


local notation "VC" => Ordered.single _ 0 (axis F i)
local notation "LC" => Ordered.single _ ∅ (singleton d : Finset L)
local notation "RC" => Ordered.single _ 0 (1 : ℕ)
local notation "XC" => spoke F (R.hub k) (axis F i)

include c a m w u in
theorem pack : Box (Q k) (R.hub k) none VC LC RC := by
  obtain ⟨t,g,e⟩ := mark c u m a w
  have v := c.sound u
  have cases' (B) (X) (r : applyAt (Q k) B X) :
      B = ∅ ∧ X = 1 ∨ B = {d} ∧ X = t • XC := by
    rcases single c m a w r with q|q
    · subst B; exact .inl ⟨rfl,v.blank _ m _ r⟩
    subst B
    exact .inr ⟨rfl,unique c m r e⟩
  have b := Single.leaf (F:=F) (p:=p) (s:=s) (d:=d)
    (G:={i | R.ofAxis i = k}) a.own a.diff a.only
  refine ⟨⟨?_,?_,?_,?_⟩,b.indep,b.order,b.last,b.clear,b.empty,b.free⟩
  · rintro (_|_)
    · exact ⟨_,0,0,1,c.labels.1.account.blank k m⟩
    exact ⟨_,e⟩
  · rintro (_|_) x r <;> rcases cases' _ _ r with ⟨y,rfl⟩|⟨y,rfl⟩
    · exact ⟨1,one_ne_zero,by simp [code]⟩
    · simp [Ordered.single,extra] at y
    · simp [Ordered.single,extra] at y
    exact ⟨t,g,by simp [code,Ordered.single,extra]⟩
  · intro l B x r q
    rcases cases' _ _ r with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · simp at q
    cases l
    · exact smul_mem _ _ (subset_span ⟨some (),Nat.zero_lt_one,rfl⟩)
    · simp [Ordered.single,extra] at q
  intro B x r
  rcases cases' _ _ r with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact subset_span ⟨none,rfl⟩
  exact smul_mem _ _ (subset_span ⟨some (),rfl⟩)

open Ledger
include c a m w u in
theorem valid : Valid (initial F p s d i) (Q k) (R.hub k) p s := by
  have col (p : Fin N → ℤ) : solid p (p i) (axis F i) := by
    intro j g
    exact congrArg p (by_contradiction fun n => g (by simp [axis,n]))
  refine ⟨?_,fun _ => col s,fun _ => col p⟩
  let e := Equiv.optionCongr (Equiv.ofUnique (Fin 1) Unit)
  have v := (pack c u m a w).reindex e (o:=none) rfl
  have eq : RC ∘ e = place 1 := by
    funext i
    cases i with
    | none => rfl
    | some j =>
      change 1 = 1-j.val
      omega
  rw [eq] at v
  have cols : VC ∘ e = (initial F p s d i).slides := by
    funext i; cases i <;> rfl
  have tags : LC ∘ e = (initial F p s d i).issues := by
    funext i; cases i <;> rfl
  rw [cols,tags] at v
  exact v

end Duplex
end NR15.Flag.Ordered
