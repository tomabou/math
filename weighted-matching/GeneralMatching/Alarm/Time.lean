import GeneralMatching.Priority.GroupCode

/-!
価格変化の累計を時刻 τ とする。外側の葉は a v + τ、それ以外は
a v + g i + stride s τ i。a v を書き換えるのは外側になる瞬間だけである。
-/
namespace GM.Alarm
open Finset WM Search Owner Priority
noncomputable section

def seen (F : Tree) (s : Paint) (v : ℕ) := Outer s (F.top v)
instance (F : Tree) (s : Paint) (v : ℕ) : Decidable (seen F s v) :=
  inferInstanceAs (Decidable (Outer _ _))

def Offset (F : Tree) (s : Paint) (y : ℕ → ℝ) (τ : ℝ) (a g : ℕ → ℝ) :=
  ∀ v ∈ F.leaves, F.height y v =
    a v + (if seen F s v then 0 else g (F.top v)) + stride s τ (F.top v)

def gap (G : Network) (a : ℕ → ℝ) (e : ℕ) := G.w e - a (G.a e) - a (G.b e)

variable {F H : Tree} {G : Network} {K : Cycles} {s s' : Paint} {τ δ : ℝ}
  {y a g y' a' g' : ℕ → ℝ} {i j k z v u w n e d : ℕ} {S T : Nodes}

theorem Offset.lit (h : Offset F s y τ a g) (hv : v ∈ F.leaves) (o : seen F s v) :
    F.height y v = a v + τ := by
  rw [h _ hv,if_pos o,add_zero,Outer.up o]

theorem Offset.wait (h : Offset F s y τ a g) (hv : v ∈ F.leaves) (w : Far s (F.top v)) :
    F.height y v = a v + g (F.top v) := by
  have no : ¬seen F s v := fun o => Outer.ne_far o w rfl
  rw [h _ hv,if_neg no,w.still,add_zero]

theorem Offset.advance (h : Offset F s y τ a g) (δ : ℝ) :
    Offset F s (Search.advance F s y δ) (τ+δ) a g := by
  intro v hv
  rw [advance_height (F.leaves_sub hv),h v hv,stride_add,add_assoc]

theorem ends (h : Design F G K) (he : e ∈ G.E) (w : G.joins v e u) :
    v ∈ F.leaves ∧ u ∈ F.leaves := by
  rw [h.leaves]
  rcases w with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact G.bounds _ he
  · exact (G.bounds _ he).symm

theorem orient (h : (upper F G.toEnds).joins i e j) :
    ∃ v u, G.joins v e u ∧ F.top v = i ∧ F.top u = j := by
  rcases h with ⟨a,b⟩|⟨a,b⟩
  · exact ⟨G.a e,G.b e,.inl ⟨rfl,rfl⟩,a,b⟩
  · exact ⟨G.b e,G.a e,.inr ⟨rfl,rfl⟩,a,b⟩

theorem Offset.arrival (h : Offset F s y τ a g) (d : Design F G K) (he : e ∈ G.E)
    (w : G.joins v e u) (o : seen F s v) (l : Far s (F.top u)) :
    gap G a e - g (F.top u) = τ + margin F G y e := by
  have ne : External F G.toEnds e := (w.rename F.top).ne (Outer.ne_far o l)
  obtain ⟨hv,hu⟩ := ends d he w
  rw [margin,slack,Tree.outside _ ne,w.eval,h.lit hv o,h.wait hu l]
  rw [gap,sub_sub (G.w e),w.eval]; ring

theorem Offset.collision (h : Offset F s y τ a g) (d : Design F G K) (he : e ∈ G.E)
    (o : seen F s (G.a e)) (l : seen F s (G.b e)) (ne : External F G.toEnds e) :
    gap G a e / 2 = τ + margin F G y e / 2 := by
  obtain ⟨hv,hu⟩ := ends d he (show G.joins (G.a e) e (G.b e) from .inl ⟨rfl,rfl⟩)
  rw [margin,slack,Tree.outside _ ne,h.lit hv o,h.lit hu l,gap]; ring

end
end GM.Alarm

