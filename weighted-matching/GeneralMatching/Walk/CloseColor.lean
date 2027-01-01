import GeneralMatching.Walk.ColorCode

/-! 縮約される子の価格を固定し、共通祖先のラベルで新しい根を作る。 -/
namespace GM.Walk
open Finset WM Search Owner Alarm Visit
noncomputable section

def freeze (n : ℕ) (τ : ℝ) (h : Cards) (i : ℕ) : Entry :=
  (i,silent (Alarm.value τ (Alarm.read n h i)))
def closeRows (n : ℕ) (τ : ℝ) (h : Cards) (z k : ℕ) (c : Ports) : Writes :=
  (z,active τ (label n h k) 0 0)::(verts c).map (freeze n τ h)
def closeTable (n : ℕ) (τ : ℝ) (h : Cards) (z k : ℕ) (c : Ports) :=
  applyAll n h (closeRows n τ h z k c)

structure Sealed (n : ℕ) (F : Tree) (s : Paint) (y : ℕ → ℝ) (τ : ℝ) (g : ℕ → ℝ)
    (h h' : Cards) (S : Nodes) (z k : ℕ) : Prop where
  card : Aligned n F s y τ g h
  sm : Peel.Short n F.I
  room : z < 2^n
  top : Outer s k
  extra : Alarm.read n h' z = active τ (s k) 0 0
  dead : ∀ i ∈ S, Alarm.read n h' i = silent (y i)
  same : ∀ i < 2^n, i ≠ z → i ∉ S → Alarm.read n h' i = Alarm.read n h i

variable {F H : Tree} {G : Network} {K L : Cycles} {s s' : Paint} {τ δ : ℝ}
  {y a g y' a' g' : ℕ → ℝ} {i j k z v u w n e d m : ℕ} {S T U : Nodes}
  {l : List ℕ}
variable {h h' : Cards} {c : Ports}

theorem close_keys (n : ℕ) (τ : ℝ) (h : Cards) (z k : ℕ) (c : Ports) :
    (closeRows n τ h z k c).map Prod.fst = z :: verts c := by
  simp [closeRows,freeze,Function.comp_def]

theorem close_fit (r : Crown F G y S z c) (sm : Peel.Short n F.I) (room : z < 2^n) :
    Trie.Fits n (z::verts c) := by
  intro i hi
  rcases List.mem_cons.mp hi with rfl|hi
  · exact room
  have v : i ∈ S := r.ring.covers ▸ List.mem_toFinset.mpr hi
  exact sm _ (F.roots (r.sub v))

theorem close_table (a : Aligned n F s y τ g h) (sm : Peel.Short n F.I)
    (r : Crown F G y S z c) (room : z < 2^n) (hk : k ∈ F.R) (top : Outer s k) :
    Sealed n F s y τ g h (closeTable n τ h z k c) S z k := by
  have set : (verts c).toFinset = S := r.ring.covers
  have t : WrittenAt n h (closeRows n τ h z k c) (closeTable n τ h z k c) := by
    apply applyAll_ok
    · rw [close_keys]; exact close_fit r sm room
    rw [close_keys,List.nodup_cons]
    exact ⟨fun h => r.new (r.sub (set ▸ List.mem_toFinset.mpr h)),r.ring.once⟩
  refine ⟨a,sm,room,top,?_,?_,?_⟩
  · have x := t.set _ List.mem_cons_self
    simp only [a.color hk] at x; exact x
  · intro i hi
    have mem := List.mem_toFinset.mp (set.symm ▸ hi : i ∈ (verts c).toFinset)
    have x := t.set _ (List.mem_cons_of_mem _ (List.mem_map_of_mem (f:=freeze n τ h) mem))
    simp only [freeze,a.price (F.roots (r.sub hi))] at x
    exact x
  · intro i hi ne no
    apply t.keep i hi
    rw [close_keys,List.mem_cons,not_or]
    exact ⟨ne,fun h => no (set ▸ List.mem_toFinset.mpr h)⟩

namespace Sealed
variable (p : Sealed n F s y τ g h h' S z k) (r : Crown F G y S z c)
include p r

theorem active_z : updated r.fold.grow s n h' z = s k := updated_eq p.extra (mem_insert_self ..)
theorem outside : Outer (updated r.fold.grow s n h') z := by rw [Outer,p.active_z r]; exact p.top

theorem same_root (hi : i ∈ F.R) (ni : i ∉ S) :
    updated r.fold.grow s n h' i = s i ∧ intercept n h' i = g i :=
  updated_old p.card (p.same _ (p.sm _ (F.roots hi)) (fun e => r.new (e ▸ hi)) ni)
    hi s (mem_insert_of_mem (mem_sdiff.mpr ⟨hi,ni⟩))

theorem aligned :
    Aligned n r.fold.grow (updated r.fold.grow s n h') (slice F.I y) τ (intercept n h') h' := by
  apply updated_ok
  · intro i hi
    rcases mem_insert.mp hi with hit|hi
    · subst i; rw [slice,if_neg r.fresh]; exact ⟨_,_,p.extra⟩
    obtain ⟨hr,no⟩ := mem_sdiff.mp hi
    have b := F.roots hr
    rw [slice,if_pos b,p.same _ (p.sm _ b) (fun e => r.new (e ▸ hr)) no]
    exact ⟨_,_,active_old p.card hr⟩
  · intro i hi no
    rw [r.nodes] at hi
    have ne : i ≠ z := fun e => no (mem_insert.mpr (.inl e))
    have b := (mem_insert.mp hi).resolve_left ne
    rw [slice,if_pos b]
    by_cases t : i ∈ S
    · exact p.dead i t
    rw [p.same i (p.sm _ b) ne t]
    exact silent_old p.card b (fun hr => no (mem_insert_of_mem (mem_sdiff.mpr ⟨hr,t⟩)))
  · intro i hi no
    rw [r.nodes,mem_insert,not_or] at no
    rw [p.same i hi no.1 (fun hr => no.2 (F.roots (r.sub hr)))]
    exact p.card.off _ hi no.2

end Sealed
end
end GM.Walk

