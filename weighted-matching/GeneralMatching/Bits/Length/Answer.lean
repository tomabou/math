import GeneralMatching.Bits.Length.Input

/-!
# 有理数の辺リストへの出力の引き戻し

頂点と辺の番号を保ったまま実数へ埋め込む。逆向きには、選択された
各辺が入力リストに属することを使うので、丸めや新たな算術を要しない。
-/
namespace GM.Bits
open WM (src dst wt total)
open WM.Bits (embedEdge)
noncomputable section

abbrev RationalOutput := Option (WM.Edges ℚ) × WM.Edges ℚ

def liftAnswers (b : RationalOutput) : Output :=
  (b.1.map (List.map embedEdge),b.2.map embedEdge)

def endsQ (P : WM.Edges ℚ) := P.map src ++ P.map dst

structure MatchingQ (H : RationalGraph) (P : WM.Edges ℚ) : Prop where
  sub : P ⊆ H.edges
  once : (endsQ P).Nodup

structure PerfectQ (H : RationalGraph) (P : WM.Edges ℚ) : Prop extends MatchingQ H P where
  cover : ∀ v < H.n, v ∈ endsQ P

def CorrectQ (H : RationalGraph) (b : RationalOutput) : Prop :=
  (b.1 = none ↔ ¬∃ P, PerfectQ H P) ∧
  (∀ M, b.1 = some M → PerfectQ H M ∧ ∀ P, PerfectQ H P → total wt M ≤ total wt P) ∧
  MatchingQ H b.2 ∧ ∀ P, MatchingQ H P → total wt P ≤ total wt b.2

variable {H : RationalGraph} {P : WM.Edges ℚ} {M : Edges} {y : Output}

theorem ends_map (P : WM.Edges ℚ) : ends (P.map embedEdge) = endsQ P := by
  rw [ends,List.map_map,List.map_map]
  rfl

theorem weight_map (P : WM.Edges ℚ) :
    total wt (P.map embedEdge) = ((total wt P : ℚ) : ℝ) := by
  rw [total,total,List.map_map,Rat.cast_list_sum,List.map_map]
  rfl

theorem MatchingQ.up (h : MatchingQ H P) :
    Matching (embed H).edges (P.map embedEdge) :=
  ⟨List.map_subset _ h.sub,by rw [ends_map]; exact h.once⟩

theorem PerfectQ.up (h : PerfectQ H P) : Perfect (embed H) (P.map embedEdge) :=
  ⟨h.toMatchingQ.up,by rw [ends_map]; exact h.cover⟩

theorem pull (h : Matching (embed H).edges M) :
    ∃ P : WM.Edges ℚ, MatchingQ H P ∧ P.map embedEdge = M := by
  have preimage (l : Edges) (hl : l ⊆ H.edges.map embedEdge) :
      ∃ L : WM.Edges ℚ, L ⊆ H.edges ∧ L.map embedEdge = l := by
    induction l with
    | nil => exact ⟨[],List.nil_subset _,rfl⟩
    | cons e l ih =>
      obtain ⟨a,b⟩ := List.cons_subset.mp hl
      obtain ⟨x,hx,rfl⟩ := List.mem_map.mp a
      obtain ⟨L,sub,rfl⟩ := ih b
      exact ⟨x::L,List.cons_subset.mpr ⟨hx,sub⟩,rfl⟩
  obtain ⟨P,sub,rfl⟩ := preimage M h.sub
  exact ⟨P,⟨sub,by rw [← ends_map]; exact h.once⟩,rfl⟩

theorem rational_answers (h : Correct (embed H) y) :
    ∃ b : RationalOutput, liftAnswers b = y ∧ CorrectQ H b := by
  rcases y with ⟨a,m⟩
  obtain ⟨no,perfect,best,hi⟩ := h
  change Matching (embed H).edges m at best
  obtain ⟨Q,hQ,rfl⟩ := pull best
  have maxQ (P : WM.Edges ℚ) (hp : MatchingQ H P) : total wt P ≤ total wt Q := by
    have t := hi _ hp.up
    change total wt (P.map embedEdge) ≤ total wt (Q.map embedEdge) at t
    rw [weight_map,weight_map] at t
    exact_mod_cast t
  cases a with
  | none =>
    refine ⟨(none,Q),rfl,iff_of_true rfl ?_,(fun _ u => by cases u),hQ,maxQ⟩
    rintro ⟨P,hp⟩
    exact no.mp rfl ⟨_,hp.up⟩
  | some m =>
    obtain ⟨hp,min⟩ := perfect m rfl
    obtain ⟨R,hR,rfl⟩ := pull hp.toMatching
    have hper : PerfectQ H R := ⟨hR,by rw [← ends_map]; exact hp.cover⟩
    refine ⟨(some R,Q),rfl,iff_of_false (by simp) (fun n => n ⟨R,hper⟩),?_,hQ,maxQ⟩
    intro S eq
    change some R = some S at eq
    obtain rfl := Option.some.inj eq
    refine ⟨hper,fun P hP => ?_⟩
    have t := min _ hP.up
    rw [weight_map,weight_map] at t
    exact_mod_cast t

end
end GM.Bits
