import GeneralMatching.Alarm.Stale

/-! 外側の葉の集合の拡大。旧予約は保存し、新しく外側になった葉の隣接辺だけを調べる。 -/
namespace GM.Alarm
open Finset WM Search Owner GM.Priority
noncomputable section

def lit (F : Tree) (s : Paint) := F.leaves.filter (seen F s)

structure Spread (F : Tree) (s : Paint) (H : Tree) (s' : Paint) (S : Nodes) : Prop where
  leaves : H.leaves = F.leaves
  old : lit F s ⊆ lit H s'
  new : S = lit H s' \ lit F s
  together : ∀ v ∈ lit F s, ∀ u ∈ lit F s, F.top v = F.top u → H.top v = H.top u

def steady (S : Nodes) (a a' : ℕ → ℝ) := ∀ v, v ∉ S → a' v = a v
def avoids (G : Network) (S : Nodes) (e : ℕ) := G.a e ∉ S ∧ G.b e ∉ S

variable {F H : Tree} {G : Network} {K : Cycles} {s s' : Paint} {τ δ : ℝ}
  {y a g y' a' g' : ℕ → ℝ} {i j k z v u w n e d : ℕ} {S T : Nodes}
variable {f f' : Priority.Values} {q m q' m' : Diary} {x : Notice} {b : Sheet} {t : Atlas}
  {r : ℕ → ℕ} {o : Option Notice} {l : List ℕ} {c : Bid}

@[simp] theorem mem_lit : v ∈ lit F s ↔ v ∈ F.leaves ∧ seen F s v := mem_filter

namespace Spread
variable (h : Spread F s H s' S)
include h

theorem sub : S ⊆ H.leaves := h.new ▸ sdiff_subset.trans (filter_subset ..)

theorem before (hv : v ∈ F.leaves) (o : seen F s v) : seen H s' v :=
  (mem_lit.mp (h.old (mem_lit.mpr ⟨hv,o⟩))).2

theorem after (hv : v ∈ F.leaves) (ne : v ∉ S) (o : seen H s' v) : seen F s v := by
  by_contra no
  exact ne (h.new.symm ▸ mem_sdiff.mpr ⟨mem_lit.mpr ⟨h.leaves.symm ▸ hv,o⟩,
    fun a => no (mem_lit.mp a).2⟩)

theorem fixed (hv : v ∈ F.leaves) (o : seen F s v) : v ∉ S :=
  fun q => (mem_sdiff.mp (h.new ▸ q)).2 (mem_lit.mpr ⟨hv,o⟩)

theorem hidden (o : ¬seen H s' v) : v ∉ S :=
  fun q => o (mem_lit.mp (mem_sdiff.mp (h.new ▸ q)).1).2

theorem separate (hv : v ∈ F.leaves) (hu : u ∈ F.leaves)
    (x : seen F s v) (y : seen F s u) (ne : H.top v ≠ H.top u) : F.top v ≠ F.top u :=
  fun eq => ne (h.together _ (mem_lit.mpr ⟨hv,x⟩) _ (mem_lit.mpr ⟨hu,y⟩) eq)

end Spread

theorem steady.gap_eq (h : steady S a a') (v : avoids G S e) :
    gap G a' e = gap G a e := by rw [gap,gap,h _ v.1,h _ v.2]

theorem Present.transfer (p : Present n F G s a f q) (h : Spread F s H s' S)
    (eq : steady S a a') (d : Design F G K) : Present n H G s' a' f q := by
  refine ⟨p.built,?_,?_⟩
  · intro e he x hx
    obtain ⟨m,l,r,rfl⟩ := p.pair _ he _ hx
    have b := G.bounds _ m
    rw [←d.leaves] at b
    refine ⟨m,h.before b.1 l,h.before b.2 r,?_⟩
    rw [duel,duel,eq.gap_eq ⟨h.fixed b.1 l,h.fixed b.2 r⟩]
  · intro u hu no c hc
    rw [h.leaves] at hu
    obtain ⟨v,e,he,w,l,rfl⟩ := p.leaf _ hu (mt (h.before hu) no) _ hc
    have hv := (ends d he w).1
    refine ⟨v,e,he,w,h.before hv l,?_⟩
    have out : avoids G S e := by
      have a := h.fixed hv l
      have b := h.hidden no
      rcases w with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · exact ⟨a,b⟩
      · exact ⟨b,a⟩
    rw [eq.gap_eq out]

theorem Charged.transfer (p : Charged n F G s a f q e) (h : Spread F s H s' S)
    (eq : steady S a a') (d : Design F G K) (he : e ∈ G.E) (out : avoids G S e) :
    Charged n H G s' a' f q e := by
  have b := G.bounds _ he
  rw [←d.leaves] at b
  have t := eq.gap_eq out
  constructor
  · intro l r ne
    have x := h.after b.1 out.1 l
    have z := h.after b.2 out.2 r
    rw [p.pair x z (h.separate b.1 b.2 x z ne),duel,duel,t]
  · intro v u w l r
    have a := ends d he w
    have no : v ∉ S := w.left.elim (fun e => e ▸ out.1) (fun e => e ▸ out.2)
    rw [t]
    exact p.leaf _ _ w (h.after a.1 no l) (mt (h.before a.2) r)

end
end GM.Alarm

