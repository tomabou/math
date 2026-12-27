import GeneralMatching.Driver
import WeightedMatching.Mirror.Decode

/-!
# §1　出現した頂点の番号付けと二重化

両側のコピーの頂点番号は 2i, 2i+1 とする。辺番号の下位二ビットは
コピー番号 (0,1) と対応辺 (2) の区別にだけ使う。
-/

namespace GM
open WM (src dst number wt total)
open WM.Mirror (Index Map rank assign assign_spec Assigned Originals original originals
  Saved stored tag project select)
noncomputable section

def clean (E : Edges) := E.filter (fun e => decide (src e ≠ dst e))

theorem clean_spec {E : Edges} {e : Edge} :
    e ∈ clean E ↔ e ∈ E ∧ src e ≠ dst e := by simp [clean]

theorem Matching.clean {E M : Edges} (h : Matching E M) : Matching (clean E) M :=
  ⟨fun _ he => clean_spec.mpr ⟨h.sub he,h.nonloop he⟩,h.once⟩

namespace Double

def label (a : Index) (k i : ℕ) := 2 * rank a.2 i + k
def copy (c : Objective) (a : Index) (k : ℕ) (e : Edge) : Edge :=
  (4*number e+k, label a k (src e), label a k (dst e), 0-score c e)
def link (i : ℕ) : Edge := (4*i+2,2*i,2*i+1,0)
def pack (c : Objective) (a : Index) (E : Edges) : Edges :=
  (clean E).map (copy c a 0) ++ (clean E).map (copy c a 1) ++ (List.range a.1).map link

def layout (E : Edges) (s : Map) := assign (ends E) s
def Ranked (G : Graph) (a : Index) := Assigned (ends G.edges).toFinset (ends G.edges).toFinset a

theorem ranked (G : Graph) (s : Map) : Ranked G (layout G.edges s) := assign_spec _ _

variable {G : Graph} {c : Objective} {a : Index} {E M : Edges} {k i : ℕ} {e : Edge}

theorem Ranked.count (h : Ranked G a) : a.1 ≤ 2*G.m ∧ a.1 ≤ G.n := by
  rw [h.size]
  refine ⟨(List.toFinset_card_le _).trans_eq (ends_length _),?_⟩
  apply le_trans _ (Finset.card_range G.n).le
  apply Finset.card_le_card
  intro v hv
  apply Finset.mem_range.mpr
  rcases mem_ends.mp (List.mem_toFinset.mp hv) with h' | h'
  · obtain ⟨b,hb,rfl⟩ := List.mem_map.mp h'
    exact (G.bounds _ hb).1
  · obtain ⟨b,hb,rfl⟩ := List.mem_map.mp h'
    exact (G.bounds _ hb).2

theorem Ranked.inj (h : Ranked G a) {u v : ℕ} (hu : u ∈ ends G.edges) (hv : v ∈ ends G.edges)
    (heq : label a k u = label a k v) : u = v := by
  apply h.unique _ (List.mem_toFinset.mpr hu) _ (List.mem_toFinset.mpr hv)
  unfold label at heq
  omega

theorem Ranked.bound (h : Ranked G a) (hk : k ≤ 1) (hi : i ∈ ends G.edges) :
    label a k i < 2*a.1 := by
  have := h.small _ (List.mem_toFinset.mpr hi)
  unfold label
  omega

theorem pack_mem : e ∈ pack c a E ↔
    (∃ x ∈ clean E, copy c a 0 x = e) ∨ (∃ x ∈ clean E, copy c a 1 x = e) ∨
    (∃ i < a.1, link i = e) := by
  simp only [pack,List.mem_append,List.mem_map,List.mem_range,or_assoc]

theorem copy_mem (hk : k = 0 ∨ k = 1) (he : e ∈ clean E) : copy c a k e ∈ pack c a E := by
  rcases hk with rfl|rfl
  · exact pack_mem.mpr (.inl ⟨_,he,rfl⟩)
  · exact pack_mem.mpr (.inr (.inl ⟨_,he,rfl⟩))

theorem Ranked.copy_legal (h : Ranked G a) (hk : k ≤ 1) (he : e ∈ clean G.edges) :
    src (copy c a k e) < 2*a.1 ∧ dst (copy c a k e) < 2*a.1 ∧
    src (copy c a k e) ≠ dst (copy c a k e) := by
  obtain ⟨he,hn⟩ := clean_spec.mp he
  have hl := mem_ends.mpr (Or.inl (WM.src_mem he))
  have hr := mem_ends.mpr (Or.inr (WM.dst_mem he))
  exact ⟨h.bound hk hl,h.bound hk hr,fun eq => hn (h.inj (k:=k) hl hr eq)⟩

theorem Ranked.legal (h : Ranked G a) (he : e ∈ pack c a G.edges) :
    src e < 2*a.1 ∧ dst e < 2*a.1 ∧ src e ≠ dst e := by
  rcases pack_mem.mp he with ⟨x,hx,rfl⟩ | ⟨x,hx,rfl⟩ | ⟨j,hj,rfl⟩
  · exact h.copy_legal (by decide) hx
  · exact h.copy_legal (by decide) hx
  · change 2*j < 2*a.1 ∧ 2*j+1 < 2*a.1 ∧ 2*j ≠ 2*j+1
    omega

theorem tag_copy (c : Objective) (a : Index) (e : Edge) (hk : k ≤ 1) :
    tag (copy c a k e) = k := by
  change 4*number e+k - 4*((4*number e+k)/4) = k
  omega

@[simp] theorem tag_link (i : ℕ) : tag (link i) = 2 := by
  change 4*i+2-4*((4*i+2)/4)=2
  omega

theorem pack_ids (G : Graph) (a : Index) (c : Objective) :
    ((pack c a G.edges).map number).Nodup := by
  have hd : ((clean G.edges).map number).Nodup := G.numbered.sublist (List.filter_sublist.map _)
  have hi (k : ℕ) : (((clean G.edges).map (copy c a k)).map number).Nodup := by
    rw [List.map_map]
    refine (hd.of_map _).map_on ?_
    intro x hx y hy he
    apply List.inj_on_of_nodup_map hd hx hy
    change 4*number x+k = 4*number y+k at he
    omega
  have hj : (((List.range a.1).map link).map number).Nodup := by
    rw [List.map_map]
    apply List.nodup_range.map_on
    intro x _ y _ he
    change 4*x+2=4*y+2 at he
    omega
  simp only [pack,List.map_append,List.nodup_append]
  refine ⟨⟨hi 0,hi 1,?_⟩,hj,?_⟩
  · intro b hb d hb' hbd
    subst d
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hb
    obtain ⟨x,_,rfl⟩ := List.mem_map.mp hx
    obtain ⟨y,hy,he⟩ := List.mem_map.mp hb'
    obtain ⟨y,_,rfl⟩ := List.mem_map.mp hy
    change 4*number y+1 = 4*number x+0 at he
    omega
  · intro b hb d hb' hbd
    subst d
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hb'
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp hz
    rcases List.mem_append.mp hb with hb|hb
    · obtain ⟨y,hy,he⟩ := List.mem_map.mp hb
      obtain ⟨y,_,rfl⟩ := List.mem_map.mp hy
      change 4*number y+0 = 4*j+2 at he
      omega
    · obtain ⟨y,hy,he⟩ := List.mem_map.mp hb
      obtain ⟨y,_,rfl⟩ := List.mem_map.mp hy
      change 4*number y+1 = 4*j+2 at he
      omega

def graph (c : Objective) (h : Ranked G a) : Graph :=
  ⟨2*a.1,pack c a G.edges,pack_ids G a c,fun _ he => ⟨(h.legal he).1,(h.legal he).2.1⟩⟩

theorem sizes (c : Objective) (h : Ranked G a) :
    (graph c h).n ≤ 2*G.n ∧ (graph c h).m ≤ 4*G.m := by
  obtain ⟨hm,hn⟩ := h.count
  have hl : (clean G.edges).length ≤ G.m := List.length_filter_le _ _
  simp only [Graph.m,graph,pack,List.length_append,List.length_map,List.length_range] at *
  omega

@[simp] theorem ends_copy (E : Edges) (c : Objective) (a : Index) (k : ℕ) :
    ends (E.map (copy c a k)) = (ends E).map (label a k) := by
  rw [ends,ends,List.map_append,List.map_map,List.map_map,List.map_map,List.map_map]
  rfl

theorem copy_match (h : Ranked G a) (c : Objective) (hm : Matching G.edges M)
    (hk : k = 0 ∨ k = 1) : Matching (graph c h).edges (M.map (copy c a k)) := by
  refine ⟨?_,?_⟩
  · intro x hx
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp hx
    exact copy_mem hk (hm.clean.sub he)
  · rw [ends_copy]
    exact hm.once.map_on fun _ hu _ hv he =>
      h.inj (ends_mono hm.sub hu) (ends_mono hm.sub hv) he

end Double
end
end GM
