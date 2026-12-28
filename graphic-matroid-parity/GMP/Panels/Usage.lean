import GMP.Panels.Place

/-!
# Paired physical positions

Each intermediate code names a slot on one side of a rectangle and
its mate on the adjacent side. At the center the same closure follows
from the shape of the queried pair. At level zero the mate is the
source itself.
-/

namespace GMP.Panels.Code

open Matrix Sum Program

variable {X : Type} {k n r : ℕ} {ds : List ℕ} {B : PhysicalBoard X k} {x : X}

def Head (c : Code X n ds) (ps : List (Pick n ds)) (x : X) : Prop :=
  ∃ p ∈ ps, ∃ j, name n ds c (Minor.atPair p.1 j) = x

def Uses (n : ℕ) : (ds : List ℕ) → Code X n ds → List (Pick n ds) → X → Prop
  | [] => fun c ps x => Head c ps x
  | r::ds => fun c ps x => Head c ps x ∨ Uses r ds c.2 (ps.map Prod.snd) x

variable {c : Code X n ds} {ps : List (Pick n ds)}

def Paired (B : PhysicalBoard X k) (c : Code X n ds) (ps : List (Pick n ds)) : Prop :=
  ∀ p ∈ ps, central B c p.1.1 p.1.2

theorem Head.level {L : X → ℕ} (h : Head c ps x) (ok : Exact L n ds c) : L x = ds.length := by
  obtain ⟨p,_,j,rfl⟩ := h
  exact ok.top.1 _

theorem Paired.other (h : Paired B c ps) (hx : Head c ps x) : Head c ps (B.mate x) := by
  obtain ⟨p,hp,j,rfl⟩ := hx
  have eq := h p hp
  unfold central at eq
  refine ⟨p,hp,?_⟩
  fin_cases j
  · exact ⟨1,by simpa [Minor.atPair] using eq.symm⟩
  · exact ⟨0,by simp [Minor.atPair,← eq,B.invol _]⟩

private theorem rows (c : Code X n (r::ds)) (ps : List (Pick n (r::ds))) (x : X) :
    (∃ i, name r ds c.2 (Minor.row (ps.map firstBlock) i) = x) ↔
      Head c.2 (ps.map Prod.snd) x := by
  constructor
  · rintro ⟨⟨i,j⟩,eq⟩
    obtain ⟨p,hp,e⟩ := List.mem_map.mp (List.get_mem (ps.map firstBlock) i)
    refine ⟨p.2,List.mem_map.mpr ⟨p,hp,rfl⟩,j,?_⟩
    change name r ds c.2 (Minor.atPair ((ps.map firstBlock).get i).1 j) = x at eq
    rw [← e] at eq
    exact eq
  · rintro ⟨q,hq,j,eq⟩
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hq
    obtain ⟨i,e⟩ := List.mem_iff_get.mp (List.mem_map.mpr ⟨p,hp,rfl⟩ :
      firstBlock p ∈ ps.map firstBlock)
    refine ⟨(i,j),?_⟩
    change name r ds c.2 (Minor.atPair ((ps.map firstBlock).get i).1 j) = x
    rw [e]
    exact eq

private theorem cols (B : PhysicalBoard X k) (c : Code X n (r::ds))
    (ps : List (Pick n (r::ds))) (x : X) :
    (∃ i, B.mate (c.1 (Minor.col (ps.map firstBlock) i)) = x) ↔ Head c ps (B.mate x) := by
  constructor
  · rintro ⟨⟨i,j⟩,eq⟩
    obtain ⟨p,hp,e⟩ := List.mem_map.mp (List.get_mem (ps.map firstBlock) i)
    refine ⟨p,hp,j,?_⟩
    change B.mate (c.1 (Minor.atPair ((ps.map firstBlock).get i).2 j)) = x at eq
    rw [← e] at eq
    rw [← eq,B.invol _]
    rfl
  · rintro ⟨p,hp,j,eq⟩
    obtain ⟨i,e⟩ := List.mem_iff_get.mp (List.mem_map.mpr ⟨p,hp,rfl⟩ :
      firstBlock p ∈ ps.map firstBlock)
    refine ⟨(i,j),?_⟩
    change B.mate (c.1 (Minor.atPair ((ps.map firstBlock).get i).2 j)) = x
    rw [e]
    exact (congrArg B.mate eq).trans (B.invol x)


theorem range_step (B : PhysicalBoard X k) (c : Code X n (r::ds))
    (ps : List (Pick n (r::ds))) (x : X) :
    x ∈ Set.range (place B c ps) ↔
      Head c.2 (ps.map Prod.snd) x ∨ Head c ps (B.mate x) ∨
      x ∈ Set.range (place B c.2 (ps.map Prod.snd)) := by
  rw [← rows c ps x,← cols B c ps x]
  constructor
  · rintro ⟨i,hi⟩
    let T := group B c.2 (ps.map Prod.snd)
    let H := Minor.Sites (ps.map firstBlock)
    change (H ⊕ T.Index) ⊕ (H ⊕ T.Index) at i
    rcases i with (i|i)|(i|i)
    · exact Or.inl ⟨i,hi⟩
    · exact Or.inr (Or.inr ⟨inl i,hi⟩)
    · exact Or.inr (Or.inl ⟨i,hi⟩)
    · exact Or.inr (Or.inr ⟨inr i,hi⟩)
  · rintro (⟨i,hi⟩|⟨i,hi⟩|⟨i|i,hi⟩)
    · exact ⟨inl (inl i),hi⟩
    · exact ⟨inr (inl i),hi⟩
    · exact ⟨inl (inr i),hi⟩
    · exact ⟨inr (inr i),hi⟩

theorem range_or_head (ok : Exact B.level n ds c) :
    x ∈ Set.range (place B c ps) ∨ Head c ps x ↔
      Uses n ds c ps x ∨ Uses n ds c ps (B.mate x) := by
  induction ds generalizing n with
  | nil =>
    change _ ↔ Head c ps x ∨ Head c ps (B.mate x)
    constructor
    · rintro (⟨i|i,_⟩|hx)
      · exact Empty.elim (show Empty from i)
      · exact Empty.elim (show Empty from i)
      · exact Or.inl hx
    · rintro (h|h)
      · exact Or.inr h
      · have e := B.source _ (h.level ok)
        rw [B.invol] at e
        exact Or.inr (e.symm ▸ h)
  | cons r ds ih =>
    have prev := ih (c := c.2) (ps := ps.map Prod.snd) ok.2
    rw [range_step]
    dsimp only [Uses]
    tauto

theorem range_iff (ok : Exact B.level n ds c) (h : ds.length = k+1)
    (paired : Paired B c ps) :
    x ∈ Set.range (place B c ps) ↔ Uses n ds c ps x ∨ Uses n ds c ps (B.mate x) := by
  rw [← range_or_head ok]
  refine ⟨Or.inl,?_⟩
  rintro (mem|head)
  · exact mem
  · cases ds with
    | nil => simp at h
    | cons r ds => exact (range_step B c ps x).mpr (Or.inr (Or.inl (paired.other head)))

theorem closed (ok : Exact B.level n ds c) (h : ds.length = k+1)
    (paired : Paired B c ps) :
    B.mate x ∈ Set.range (place B c ps) ↔ x ∈ Set.range (place B c ps) := by
  rw [range_iff ok h paired,range_iff ok h paired,B.invol,or_comm]

end GMP.Panels.Code
