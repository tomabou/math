import Rank2.Index.Store

/-! Two arrays of row class identifiers can be merged in linear work. -/

set_option autoImplicit false
noncomputable section
namespace Rank2.Keys
open Matrix Run Code Polynomial Internal Local
variable {n d w u v h b m l r : ℕ} {K I J : Type} [Field K] [DecidableEq K]
    {g : Gauge K} {P Q : ℕ[X]} {z : Fin d → K}

variable {f t : Fin n → Fin n} {L : Fin n → Fin n → Fin n}

theorem fills (g : Gauge K) (f t : Fin n → Fin n) (L : Fin n → Fin n → Fin n) (l : List (Fin n)) :
    ∃ M, Meets ((loop fill l).run (height g) ((f,t),L)) ((f,t),M) (l.length*10) 0 ∧
      ∀ i, i ∈ l ∨ Has f t L i → Has f t M i := by
  induction l generalizing L with
  | nil =>
    exact ⟨L,⟨rfl,le_rfl,le_rfl⟩,fun i h => h.resolve_left (List.not_mem_nil)⟩
  | cons j l ih =>
    obtain ⟨M,hm,he⟩ := ih (set L (f j) (t j) j)
    refine ⟨M,(seq_meets (fill_ok g f t L j).run hm).weaken (by simp; omega) le_rfl,?_⟩
    intro i hi
    apply he
    rw [List.mem_cons] at hi
    rcases hi with (rfl|hi)|hi
    · exact Or.inr (set_same _)
    · exact Or.inl hi
    · exact Or.inr (set_old hi _)

def gather (n : ℕ) : Code (Pairs n) (Both (Ids n) (Dict n)) :=
  .pair (.tab fun i => .read (.read .snd (atIdx (.seq .fst .fst) i))
    (atIdx (.seq .fst .snd) i)) .snd

theorem gather_ok (g : Gauge K) (f t : Fin n → Fin n) (L : Fin n → Fin n → Fin n) :
    Cost g (gather n) ((f,t),L) ((fun i => L (f i) (t i)),L) (n*8) 0 := by
  have ho := Cost.fst (B:=Both (Ids n) (Ids n)) (D:=Dict n) (h:=0) (g:=g) (y:=(f,t))
    ⟨fun _ => trivial,fun _ => trivial⟩ L
  have hl := Cost.snd (A:=Both (Ids n) (Ids n)) (B:=Dict n) (h:=0) (g:=g) (y:=L)
    (f,t) (fun _ _ => trivial)
  have ht := (Cost.table (fun i => (hl.read (ho.left.get i)).read (ho.right.get i))).pair hl
  rw [Fintype.card_fin] at ht
  exact ht

def fuse (n : ℕ) : Code (Pairs n) (Both (Ids n) (Dict n)) :=
  .seq (loop fill (List.finRange n)) (gather n)

theorem fuse_ok (g : Gauge K) (f t : Fin n → Fin n) (L : Fin n → Fin n → Fin n) :
    ∃ u M, Cost g (fuse n) ((f,t),L) (u,M) (n*18) 0 ∧
      ∀ i j, u i = u j ↔ f i = f j ∧ t i = t j := by
  obtain ⟨M,hm,hh⟩ := fills g f t L (List.finRange n)
  rw [List.length_finRange] at hm
  refine ⟨fun i => M (f i) (t i),M,⟨(seq_meets hm (gather_ok g f t M).run).weaken
    (by omega) le_rfl,⟨fun _ => trivial,fun _ _ => trivial⟩⟩,?_⟩
  intro i j
  have he (a : Fin n) := hh a (Or.inl (List.mem_finRange a))
  constructor
  · intro ht
    exact ⟨(he i).1.symm.trans ((congrArg f ht).trans (he j).1),
      (he i).2.symm.trans ((congrArg t ht).trans (he j).2)⟩
  · rintro ⟨h₁,h₂⟩; dsimp only; rw [h₁,h₂]

end Rank2.Keys
