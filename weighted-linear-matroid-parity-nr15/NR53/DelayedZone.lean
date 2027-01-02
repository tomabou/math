import NR53.DelayedFinish
import NR53.DelayedContacts
import NR53.DelayedPull
import NR53.DelayedLines

/-! Delayed issue and union are a single sound transition. The ray is computed before the unions, never replaced afterwards. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Skew.Hubs
open Matrix Finset Classical

section
variable {F I U H : Type} [Field F] [Fintype I] [DecidableEq I]
  [Fintype U] {D : Family F I U} {R : Hubs D H} {E : R.Resolution}
  {M : Table F H I} {L : Posted F I} {i j : I} {k l : H} {x z : I → F}
namespace Delayed
variable {A : Set I} {T S : Finset U} {μ : H → H} {q : I → F}
variable {σ : I → ℕ} {m n t : ℕ} {y : I → F} {a : H}
namespace Frame
variable (b : Frame E M L σ)
variable (p : R.permits M i) (s : ¬Pressure D R M L σ i)
  (c : ¬L.used i) (f : Fresh L σ n) (r : R.Keeps M (L.add i (R.ray M i)) i a)
local notation "posts" => L.add i (R.ray M i)
local notation "finalM" => finish R M posts i a

include b p s c f r

theorem finish_fuse (v : trigger R M posts i) :
    Fuse E M a (R.collect M posts i) := by
  have u := b.partner p s c f r.1
  refine ⟨b.toSheet,u.1,r.1,fun {_} t => (b.partner p s c f t).1,fun {_} t => r.2 _ t,
    fun {_} t => E.eqv.trans (b.partner p s c f t).2 (E.eqv.symm u.2),
    (E.same u.2).mpr ?_⟩
  rcases v with ⟨j,w,_⟩|h
  · exact (b.collision_with p s c f w).1
  · exact b.full_input p (b.parent _ p.1).issued h

theorem finish_ready :
    Frame E finalM L σ ∧ R.permits finalM i ∧
      (¬(finalM (R.ofAxis i)).wide → R.ray M i = axis F i) := by
  unfold finish
  split
  next h =>
    have v := b.finish_fuse p s c f r h
    refine ⟨b.merged v,v.retains p,?_⟩
    rw [merge,ite_eq_left collect_self]
    exact fun a => False.elim (a trivial)
  next h =>
    have e : (M (R.ofAxis i)).entry i = 0 := by_contra fun v => h (.inr v)
    exact ⟨b,p,fun _ => by rw [ray,Cell.fix,e,zero_div,zero_smul,sub_zero]⟩

theorem commit : Frame E finalM posts (Function.update σ i n) := by
  obtain ⟨v,d,m⟩ := b.finish_ready p s c f r
  refine ⟨v.toSheet,b.book_next p s c f,
    fun _ h => (v.parent _ h).more c f,fun _ u => u.elim (by rintro rfl; exact d)
      (v.permits _),?_,?_,?_,b.finish_link c _ _⟩
  · rintro j (rfl|h)
    · rw [Function.update_self];exact f.lt (v.parent _ d.1).issued
    · rw [stay c h];exact v.early _ h
  · intro j h l g
    exact finish_congr ((b.post p c f).2.1 _ h _ g)
  · rintro j (rfl|h)
    · rw [Posted.fresh];exact m
    · rw [L.same c h];exact v.narrow _ h

end Frame
end Delayed
end

/-! Permission may be increased. Each live group keeps an allowed unprotected pin, and previously issued directions never use a protected coordinate as their correction. -/
section
variable {F I U H : Type} [Field F] [Fintype I] [DecidableEq I]
  [Fintype U] {D : Family F I U} {R : Hubs D H} {E : R.Resolution}
  {M : Table F H I} {L : Posted F I} {i j : I} {k l : H} {x : I → F}
namespace Delayed
variable {A : Set I} {T S : Finset U} {μ : H → H} {q : I → F}
variable {σ : I → ℕ} {m n t : ℕ} {y : I → F} {a : H}
variable {P : I → Prop} {N : Table F H I} {G : Posted F I} {τ : I → ℕ}
  {B : Set I}

section

structure Zone (R : Hubs D H) (M : Table F H I) (L : Posted F I)
    (A : Set I) (P : I → Prop) : Prop where
  pin : ∀ k, (M k).live → (M k).pin ∈ A ∧ ¬P (M k).pin
  hub : ∀ k, (M k).live → R.hub k ∈ A
  inside : ∀ i, L.used i → Inside A (L.v i)
  protect : ∀ i, L.used i → ∀ j, j ≠ i → L.v i j ≠ 0 → ¬P j

def HubsIn (R : Hubs D H) (A : Set I) := ∀ i ∈ A, R.hub (R.ofAxis i) ∈ A

def Valid (D : Family F I U) (R : Hubs D H) (M : Table F H I) (L : Posted F I)
    (σ : I → ℕ) (A : Set I) (P : I → Prop) :=
  ∀ i ∈ A, P i → ¬(M (R.ofAxis i)).live →
    ∃ j ∈ A, ¬P j ∧ R.ofAxis j = R.ofAxis i ∧ Heard D L σ j

theorem zone_start (R : Hubs D H) (A : Set I) (P : I → Prop) :
    Zone R R.blank Posted.nil A P :=
  ⟨fun _ t => False.elim (Nat.lt_irrefl _ t),fun _ t => False.elim (Nat.lt_irrefl _ t),
    fun _ t => False.elim t,fun _ t => False.elim t⟩

namespace Zone
variable (z : Zone R M L A P)
include z

theorem enlarge (e : A ⊆ B) : Zone R M L B P :=
  ⟨fun _ h => ⟨e (z.pin _ h).1,(z.pin _ h).2⟩,fun _ h => e (z.hub _ h),
    fun _ h _ d => z.inside _ h _ (fun t => d (e t)),z.protect⟩

theorem woken (h : HubsIn R A) (u : i ∈ A) (v : ¬P i) :
    Zone R (wake R M i t x) L A P := by
  refine ⟨?_,?_,z.inside,z.protect⟩
  · intro k
    by_cases d : k = R.ofAxis i
    · subst k;rw [wake_here];exact fun _ => ⟨u,v⟩
    rw [wake_away d];exact z.pin _
  · intro k
    by_cases d : k = R.ofAxis i
    · subst k;exact fun _ => h i u
    rw [wake_away d];exact z.hub _

theorem merged {d : I → Prop} (f : Fuse E M a d) : Zone R (merge M a d) L A P := by
  refine ⟨?_,fun k l => z.hub k ((f.live k).mp l),z.inside,z.protect⟩
  intro k
  rw [merge]
  split
  · exact z.pin _
  · exact z.pin _

end Zone

end

/-! An allowed candidate uses only an allowed passive axis in the correction. The issued list retains that property when the group is immediately welded to its contacts. -/
namespace Zone
variable (z : Zone R M L A P)

include z

theorem added (h : i ∈ A) (p : R.permits M i) (c : ¬L.used i) :
    Zone R M (L.add i (R.ray M i)) A P := by
  obtain ⟨l,d⟩ := z.pin _ p.1
  refine ⟨z.pin,z.hub,?_,?_⟩
  · rintro j (rfl|u)
    · rw [Posted.fresh]
      intro k m
      simp [ray,Cell.fix,axis,show k ≠ j from fun v => m (v ▸ h),
        show k ≠ (M (R.ofAxis j)).pin from fun v => m (v ▸ l)]
    · rw [L.same c u];exact z.inside _ u
  · rintro j (rfl|u)
    · rw [Posted.fresh]
      intro k m t
      by_cases a : k = (M (R.ofAxis j)).pin
      · exact a.symm ▸ d
      exact (t (by simp [ray,Cell.fix,axis,m,a])).elim
    · rw [L.same c u];exact z.protect _ u

theorem committed (b : Frame E M L σ) (h : i ∈ A)
    (p : R.permits M i) (s : ¬Pressure D R M L σ i)
    (c : ¬L.used i) (f : Fresh L σ n) (r : R.Keeps M (L.add i (R.ray M i)) i a) :
    Zone R (finish R M (L.add i (R.ray M i)) i a) (L.add i (R.ray M i)) A P := by
  unfold finish
  split
  next w => exact (z.added h p c).merged (b.finish_fuse p s c f r w)
  · exact z.added h p c

end Zone

/-! The three local transitions of the delayed scan. Choices and tests depend only on the active book and the permission/avoidance masks, never on the unknown resolution. -/
section

structure Desk (F H I : Type) where
  M : Table F H I
  L : Posted F I
  order : I → ℕ
  next : ℕ

namespace Desk
variable (u : Desk F H I)

def init (R : Hubs D H) : Desk F H I := ⟨R.blank,Posted.nil,fun _ => 0,2⟩

def wakeAt (R : Hubs D H) (i : I) (t : ℕ) (x : I → F) : Desk F H I :=
  {u with M := wake R u.M i t x}

def pullAt (R : Hubs D H) (i j : I) : Desk F H I :=
  {u with M := pull R u.M i j}

def addAt (R : Hubs D H) (i : I) (a : H) : Desk F H I :=
  let G := u.L.add i (R.ray u.M i)
  ⟨finish R u.M G i a,G,Function.update u.order i u.next,u.next+1⟩

def Done (R : Hubs D H) (A : Set I) :=
  (∀ i ∈ A, R.permits u.M i → u.L.used i) ∧
  ∀ i ∈ A, ¬(u.M (R.ofAxis i)).live → ¬Heard D u.L u.order i

end Desk

structure Good (E : R.Resolution) (A : Set I) (P : I → Prop) (u : Desk F H I) : Prop where
  frame : Frame E u.M u.L u.order
  zone : Zone R u.M u.L A P
  fresh : Fresh u.L u.order u.next
  valid : Valid D R u.M u.L u.order A P
  hubs : HubsIn R A

inductive Move (R : Hubs D H) (A : Set I) (P : I → Prop) (u : Desk F H I) :
    Desk F H I → Prop where
  | wake {i : I} {t : ℕ} {x : I → F} : i ∈ A → ¬P i → ¬(u.M (R.ofAxis i)).live →
      First D u.L u.order i t x → Move R A P u (u.wakeAt R i t x)
  | rise {i j : I} : i ∈ A → R.permits u.M i → ¬u.L.used i →
      Pressure D R u.M u.L u.order i → u.L.used j → u.order j = (u.M (R.ofAxis i)).time →
      Move R A P u (u.pullAt R i j)
  | issue {i : I} {a : H} : i ∈ A → R.permits u.M i → ¬u.L.used i →
      ¬Pressure D R u.M u.L u.order i →
      R.Keeps u.M (u.L.add i (R.ray u.M i)) i a → Move R A P u (u.addAt R i a)

end

end Delayed
end

end NR53.Skew.Hubs
