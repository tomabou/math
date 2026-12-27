import GeneralMatching.Alarm.Refresh

/-! 根の局所データに変更がないとき、予約は有効なままである。 -/
namespace GM.Alarm
open Finset WM Search Owner GM.Priority
noncomputable section
variable {F H : Tree} {G : Network} {K : Cycles} {s s' : Paint} {τ δ : ℝ}
  {y a g y' a' g' : ℕ → ℝ} {i j k z v u w n e d : ℕ} {S T : Nodes}
variable {f f' : Priority.Values} {q m q' m' : Diary} {x : Notice} {b : Sheet} {t : Atlas}
  {r : ℕ → ℕ} {o : Option Notice} {l : List ℕ} {c : Bid}
variable {h h' : Cards} {r' : ℕ → ℕ} {tags : Tags}

structure Unchanged (F : Tree) (s : Paint) (y g : ℕ → ℝ)
    (H : Tree) (s' : Paint) (y' g' : ℕ → ℝ) (i : ℕ) : Prop where
  root : i ∈ F.R ↔ i ∈ H.R
  same : i ∈ F.R → H.tips i = F.tips i ∧ s' i = s i ∧ y' i = y i ∧ g' i = g i

theorem atRoot (hi : i ∈ F.R) : u ∈ F.tips i ↔ u ∈ F.leaves ∧ F.top u = i := by
  rw [Tree.mem_tips]
  exact ⟨fun h => ⟨h.2,Tree.top_eq hi h.1⟩,
    fun h => ⟨h.2 ▸ Tree.located (F.leaves_sub h.1),h.1⟩⟩

namespace Unchanged
variable (b0 : Unchanged F s y g H s' y' g' i)
include b0

theorem symm : Unchanged H s' y' g' F s y g i := by
  refine ⟨b0.root.symm,fun h => ?_⟩
  obtain ⟨a,b,c,e⟩ := b0.same (b0.root.mpr h)
  exact ⟨a.symm,b.symm,c.symm,e.symm⟩

theorem transfer (leaves : H.leaves = F.leaves) (old : Request F s y τ g f i x) :
    Request H s' y' τ g' f i x := by
  have hi := old.root
  have hi' := b0.root.mp hi
  obtain ⟨tips,c,p,b⟩ := b0.same hi
  cases old with
  | openAt _ hb o =>
    have hb' : i ∈ H.branch :=
      Tree.mem_branch.mpr ⟨H.roots hi',by rw [leaves]; exact (Tree.mem_branch.mp hb).2⟩
    have in' : Inner s' i := by rw [Inner,c]; exact o
    rw [show expire y τ i = expire y' τ i by rw [expire,expire,p]]
    exact .openAt hi' hb' in'
  | @reach u m _ o hu eq val =>
    have hu' := (atRoot (u:=u) hi').mp (tips.symm ▸ (atRoot hi).mpr ⟨hu,eq⟩)
    have far : Far s' i := by rw [Far,c]; exact o
    rw [show visit g i m = visit g' i m by rw [visit,visit,b]]
    exact .reach hi' far hu'.1 hu'.2 val

end Unchanged

theorem Prepared.transfer (p : Prepared n H s' y' τ g' r t tags h)
    (data : Sync n H.leaves (pin n t) f b) (m0 : Booked n F s y τ g f m)
    (leaves : H.leaves = F.leaves) (sm : ∀ i ∈ l, i < 2^n)
    (keep : ∀ i < 2^n, i ∉ l → Unchanged F s y g H s' y' g' i) :
    Booked n H s' y' τ g' f (refresh n tags h b m l) := by
  apply p.refresh_ok data m0.built sm
  intro i hi no
  have same := keep i hi no
  exact (m0.root i hi).congr fun _ => ⟨same.transfer leaves,same.symm.transfer leaves.symm⟩

end
end GM.Alarm

