import GeneralMatching.Walk.Close

/-! 親の時刻補正を各子が引き継ぐ。親自身と交互森の外側の子も一度ずつ書き換える。 -/
namespace GM.Opening
open Finset WM Search Owner Alarm Visit Walk
noncomputable section

def childRow (n : ℕ) (τ : ℝ) (h : Cards) (z : ℕ) (x : ℕ × Search.Label) : Entry :=
  (x.1,active τ x.2 (Alarm.value τ (Alarm.read n h x.1)) (offset τ (Alarm.read n h z)))

def rows (n : ℕ) (τ : ℝ) (h : Cards) (z i b : ℕ) (l : Patch) : Writes :=
  (z,silent 0)::(i,move τ (out b) (Alarm.read n h i))::l.map (childRow n τ h z)

def table (n : ℕ) (τ : ℝ) (h : Cards) (z i b : ℕ) (l : Patch) :=
  applyAll n h (rows n τ h z i b l)

structure Repainted (n : ℕ) (F : Tree) (s : Paint) (y : ℕ → ℝ) (τ : ℝ) (g : ℕ → ℝ)
    (h h' : Cards) (z i b : ℕ) (l : Patch) : Prop where
  card : Aligned n F s y τ g h
  sm : Peel.Short n F.I
  inner : Inner s z
  old : i ∈ F.R
  outer : Outer s i
  keys : Catalog (F.C z) id (l.map Prod.fst)
  dead : Alarm.read n h' z = silent 0
  moved : Alarm.read n h' i = active τ (out b) (y i) (g i + stride s τ i)
  child : ∀ j q, (j,q) ∈ l → Alarm.read n h' j = active τ q (y j) (g z + stride s τ z)
  same : ∀ j < 2^n, j ≠ z → j ≠ i → j ∉ F.C z → Alarm.read n h' j = Alarm.read n h j

variable {F : Tree} {G : Network} {K : Cycles} {s : Paint} {y g : ℕ → ℝ}
  {n i j k z e f a b d v : ℕ} {τ : ℝ} {h h' : Cards} {l : Patch}
  {E : Context} {X : State} {M : World} {p : Ports}

theorem rows_keys (n : ℕ) (τ : ℝ) (h : Cards) (z i b : ℕ) (l : Patch) :
    (rows n τ h z i b l).map Prod.fst = z::i::l.map Prod.fst := by
  simp [rows,childRow,Function.comp_def]

theorem fits {u : List ℕ} (sm : Peel.Short n F.I)
    (hz : z ∈ F.R) (hi : i ∈ F.R) (cat : Catalog (F.C z) id u) :
    Trie.Fits n (z::i::u) := by
  intro j hj
  rcases List.mem_cons.mp hj with rfl|h
  · exact sm _ (F.roots hz)
  rcases List.mem_cons.mp h with rfl|h
  · exact sm _ (F.roots hi)
  exact sm _ (F.kids _ (F.roots hz) (cat.indices.2 ▸ List.mem_toFinset.mpr h))

theorem table_ok (a : Aligned n F s y τ g h) (sm : Peel.Short n F.I)
    (o : Unfold F y z) (inner : Inner s z) (hi : i ∈ F.R) (outer : Outer s i)
    (cat : Catalog (F.C z) id (l.map Prod.fst)) (b : ℕ) :
    Repainted n F s y τ g h (table n τ h z i b l) z i b l := by
  have mem (j : ℕ) : j ∈ l.map Prod.fst ↔ j ∈ F.C z := by
    rw [←List.mem_toFinset,cat.indices.2]
  have t : WrittenAt n h (rows n τ h z i b l) (table n τ h z i b l) := by
    apply applyAll_ok
    · rw [rows_keys]; exact fits sm o.root hi cat
    rw [rows_keys,List.nodup_cons,List.nodup_cons,List.mem_cons,not_or,mem,mem]
    exact ⟨⟨fun eq => not_outer inner (eq.symm ▸ outer),disjoint_left.mp o.dis o.root⟩,
      disjoint_left.mp o.dis hi,cat.indices.1⟩
  refine ⟨a,sm,inner,hi,outer,cat,t.set _ List.mem_cons_self,?_,?_,?_⟩
  · have eq := t.set _ (List.mem_cons_of_mem _ List.mem_cons_self)
    simp only [move,a.price (F.roots hi),a.shift hi] at eq
    exact eq
  · intro j q hq
    have hj : j ∈ F.C z := (mem _).mp (List.mem_map.mpr ⟨_,hq,rfl⟩)
    have eq := t.set _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      (List.mem_map_of_mem (f:=childRow n τ h z) hq)))
    simp only [childRow,a.price (F.kids _ (F.roots o.root) hj),a.shift o.root] at eq
    exact eq
  · intro j hj nz ni no
    apply t.keep j hj
    rw [rows_keys,List.mem_cons,List.mem_cons,mem]
    exact not_or.mpr ⟨nz,not_or.mpr ⟨ni,no⟩⟩

namespace Repainted
variable (r : Repainted n F s y τ g h h' z i b l) (o : Unfold F y z)
include r

theorem ne : i ≠ z := fun eq => not_outer r.inner (eq ▸ r.outer)

include o

theorem old_read (hj : j ∈ F.R) (nz : j ≠ z) (ni : j ≠ i) :
    Alarm.read n h' j = Alarm.read n h j :=
  r.same j (r.sm j (F.roots hj)) nz ni (disjoint_left.mp o.dis hj)

theorem same_root (hj : j ∈ F.R) (nz : j ≠ z) (ni : j ≠ i) :
    Walk.updated o.tree s n h' j = s j ∧ intercept n h' j = g j :=
  updated_old r.card (r.old_read o hj nz ni) hj s (o.old hj nz)

theorem previous : Walk.updated o.tree s n h' i = out b := updated_eq r.moved (o.old r.old r.ne)

theorem assigned : Written (Walk.updated o.tree s n h') l := by
  intro j q m
  have hj : j ∈ F.C z := r.keys.indices.2 ▸ List.mem_toFinset.mpr
    (List.mem_map.mpr ⟨_,m,rfl⟩)
  exact updated_eq (r.child j q m) (o.inside hj)

omit o in
theorem inherited (hj : j ∈ F.C z) :
    ∃ q, Alarm.read n h' j = active τ q (y j) (g z + stride s τ z) := by
  obtain ⟨⟨a,q⟩,m,eq⟩ := List.mem_map.mp (r.keys.get hj)
  change a = j at eq
  subst a; exact ⟨q,r.child _ _ m⟩

theorem aligned : Aligned n o.tree (Walk.updated o.tree s n h') y τ (intercept n h') h' := by
  apply updated_ok
  · intro j hj
    rw [o.roots] at hj
    rcases mem_union.mp hj with hr|hc
    · obtain ⟨nz,hr⟩ := mem_erase.mp hr
      by_cases eq : j = i
      · subst j; exact ⟨_,_,r.moved⟩
      rw [r.old_read o hr nz eq]; exact ⟨_,_,active_old r.card hr⟩
    obtain ⟨q,m⟩ := r.inherited hc; exact ⟨_,_,m⟩
  · intro j hj no
    obtain ⟨nz,hj⟩ := mem_erase.mp hj
    have hr : j ∉ F.R := fun hr => no (o.old hr nz)
    rw [r.same _ (r.sm _ hj) nz (fun eq => hr (eq.symm ▸ r.old)) (fun hc => no (o.inside hc))]
    exact silent_old r.card hj hr
  · intro j hj no
    by_cases eq : j = z
    · subst j; rw [r.dead]; rfl
    have out : j ∉ F.I := fun hx => no (mem_erase.mpr ⟨eq,hx⟩)
    rw [r.same _ hj eq (fun hit => out (hit.symm ▸ F.roots r.old))
      (fun hc => out (F.kids _ (F.roots o.root) hc))]
    exact r.card.off _ hj out

end Repainted

end
end GM.Opening

