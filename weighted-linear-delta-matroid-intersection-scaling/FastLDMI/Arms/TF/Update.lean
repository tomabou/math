import FastLDMI.Arms.TF.Rank

/-! # Keeping an installed flag when the interior matrix is unchanged -/

open Matrix Finset LDMI
open scoped Matrix
namespace FastLDMI.Arms
open Polar

variable {V K : Type} [Fintype V] [DecidableEq V] [Field K]
    {h : V → V} {B C : Matrix V V K} {A : Site V K} {s : Finset V} {r : V → K}
    {n : ℕ} {F : TF.Book V K n}

def Agree (B C : Matrix V V K) (s : Finset V) :=
  ∀ i ∈ s, ∀ j ∈ s, B i j = C i j

omit [Fintype V] [DecidableEq V] [Field K] in
theorem Agree.symm (d : Agree B C s) : Agree C B s :=
  fun _ a _ b => (d _ a _ b).symm

omit [Fintype V] [DecidableEq V] [Field K] in
theorem Agree.sub (d : Agree B C s) {t : Finset V} (m : t ⊆ s) : Agree B C t :=
  fun _ a _ b => d _ (m a) _ (m b)

omit [DecidableEq V] in
theorem Clean.congr (c : Clean h B s) (a : Alt C) (d : Agree B C s) :
    Clean h C s :=
  ⟨c.binary,a,c.whole,fun t m n y => c.none t m n (y.congr (d.sub m))⟩

omit [DecidableEq V] in
theorem Site.Active.congr (c : A.Active h B) (d : Agree B C A.zone) :
    A.Active h C :=
  ⟨c.whole,c.mem,c.one,fun _ m => hit_congr (c.power _ m) d (fun _ _ => ⟨rfl,rfl⟩)⟩

theorem March.congr {P : List (Site V K)} {t : Finset V}
    (c : March h B s P t) (d : Agree B C s) : March h C s P t := by
  induction c with
  | nil => exact .nil _
  | cons a e k _ ih =>
    rw [e] at d ⊢
    refine .cons (a.congr (d.sub subset_union_left)) rfl
      ⟨k.disjoint,fun i m j n => ?_⟩ (ih (d.sub subset_union_right))
    rw [← d _ (mem_union_left _ m) _ (mem_union_right _ n),k.entries _ m _ n,
      d _ (mem_union_left _ a.mem) _ (mem_union_right _ n)]

namespace TF

omit [DecidableEq V] in
theorem Success.congr (c : Success h B A r s) (d : Agree B C A.zone) :
    Success h C A r s :=
  ⟨c.1,kernel_congr c.2 (d.sub c.1.sub) (fun _ _ => ⟨rfl,rfl⟩)⟩

omit [DecidableEq V] in
theorem Maximal.congr (c : Maximal h B A r s) (d : Agree B C A.zone) :
    Maximal h C A r s :=
  ⟨c.1.congr d,fun _ m y => c.2 _ m (y.congr d.symm)⟩

omit [DecidableEq V] in
theorem Book.Rule.congr (c : F.Rule h B A) (a : Alt C) (d : Agree B C A.zone) :
    F.Rule h C A :=
  ⟨c.clean.congr a d,c.active.congr d,c.count,
    fun _ m k => c.miss _ m (hit_congr k d.symm (fun _ _ => ⟨rfl,rfl⟩)),
    fun _ _ m => (c.first _ _ m).congr d⟩

end TF
end FastLDMI.Arms

