import Rank2.Internal.BagWeb

/-! Recover the top representative of every vertex from the owner
vector returned by refinement. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Internal.Bag
open Set Cut
open scoped Classical
variable {V : Type} {E : V → V → Prop} {G : Web V ℕ} {p : Priority G}
  {P : Set V} {B : V → Set V} {o x y i j : V} {f : V → V}

def climb (o : V) (f : V → V) : ℕ → V → V
  | 0 => id
  | n+1 => fun i => if f i = o then i else climb o f n (f i)

theorem section_step (h : Section p o P f B) (hi : i ∈ P) (he : f i ≠ o) :
    f i ∈ P ∧ p.rank (f i) < p.rank i ∧ B i ⊆ B (f i) := by
  have mem := (h.bound _ hi).resolve_left he
  have hs := h.shell _ mem
  have sub := hs.layer.sub i ⟨hi,rfl⟩
  have a := sub (h.shell i hi).base.mem
  exact ⟨mem,lt_of_le_of_ne (hs.base.first.2 i a.1) (fun eq => a.2 (p.inj eq.symm)),
    sub.trans Set.sdiff_subset⟩

theorem climbed (h : Section p o P f B) (hi : i ∈ P) (n : ℕ) (h₁ : p.rank i < n) :
    climb o f n i ∈ child P f o ∧ B i ⊆ B (climb o f n i) := by
  induction n generalizing i with
  | zero => omega
  | succ n ih =>
    simp only [climb]
    by_cases e : f i = o
    · rw [ite_eq_left e]; exact ⟨⟨hi,e⟩,Subset.rfl⟩
    rw [ite_eq_right e]
    obtain ⟨hm,hl,ha⟩ := section_step h hi e
    obtain ⟨r,u⟩ := ih hm (by omega)
    exact ⟨r,ha.trans u⟩

def top (P : Set V) (o : V) (f : V → V) (n : ℕ) (i : V) :=
  if i ∈ P then climb o f n i else i

structure Tops (p : Priority G) (o : V) (P : Set V) (f : V → V) (B : V → Set V)
    (u : V → V) : Prop where
  sect : Section p o P f B
  high : ∀ i ∈ P, u i ∈ child P f o ∧ i ∈ B (u i)
  out : ∀ i ∉ P, u i = i

theorem tops (h : Section p o P f B) {n : ℕ} (h₁ : ∀ i, p.rank i < n) :
    Tops p o P f B (top P o f n) := by
  refine ⟨h,?_,fun i hi => ite_eq_right hi⟩
  intro i hi
  obtain ⟨a,b⟩ := climbed h hi n (h₁ i)
  rw [top,ite_eq_left hi]
  exact ⟨a,b (h.shell i hi).base.mem⟩

variable {u : V → V}

theorem Tops.single (t : Tops p o P f B u) (hi : i ∉ P) (e : u j = u i) : j = i := by
  rw [t.out i hi] at e
  by_cases hj : j ∈ P
  · exact (hi (e ▸ (t.high j hj).1.1)).elim
  exact (t.out _ hj).symm.trans e

theorem Tops.same (t : Tops p o P f B u) (hi : i ∈ P) (hj : j ∈ child P f o)
    (e : i ∈ B j) : u i = j :=
  t.sect.top.unique _ (t.high _ hi).1 _ hj ⟨i,(t.high _ hi).2,e⟩

theorem Tops.tie (t : Tops p o P f B u) (hi : i ∈ P) : tie u i = B (u i) := by
  ext j
  obtain ⟨ht,hb⟩ := t.high _ hi
  constructor
  · intro he
    have hj : j ∈ P := by
      by_contra hn
      exact hn ((t.single hn (mem_tie.mp he).symm) ▸ hi)
    rw [← mem_tie.mp he]
    exact (t.high _ hj).2
  · intro hj
    exact t.same (t.sect.top.sub _ ht hj) ht hj

theorem Tops.stable (t : Tops p o P f B u) (i : V) : u (u i) = u i := by
  by_cases hi : i ∈ P
  · have a := (t.high _ hi).1
    exact t.same a.1 a (t.sect.top.first a)
  · rw [t.out i hi,t.out i hi]

theorem Tops.outside (t : Tops p o P f B u) (hi : i ∉ P) :
    Bag.tie u i = {i} := by
  ext j
  exact ⟨t.single hi,fun h => congrArg u (show j = i from h)⟩

theorem Tops.pieces {g : Graph E} {p : Priority (Bag.web g)}
    (t : Tops p o {x,y}ᶜ f B u) (n : x ≠ y) : Pieces E x y u := by
  have hx : x ∉ ({x,y}ᶜ : Set V) := by simp
  have hy : y ∉ ({x,y}ᶜ : Set V) := by simp
  refine ⟨⟨t.stable,?_,?_⟩,fun _ => t.single hx,fun _ => t.single hy,?_⟩
  · intro i
    by_cases hi : i ∈ ({x,y}ᶜ : Set V)
    · rw [t.tie hi]
      exact (side_web _ _).mp (t.sect.top.split _ (t.high i hi).1)
    · rw [t.outside hi]; exact Side.single _ _
  · intro i
    by_cases hi : i ∈ ({x,y}ᶜ : Set V)
    · have h := t.sect.top.base _ (t.high i hi).1
      exact ⟨p.parent (u i),fun he => h.outside (by rw [← t.tie hi]; exact he),h.edge⟩
    · have hn : ({i}ᶜ : Set V).Nonempty := by
        by_cases ix : x = i
        · exact ⟨y,show y ≠ i by rw [← ix]; exact n.symm⟩
        · exact ⟨x,ix⟩
      obtain ⟨j,hj,z,hz,e⟩ := g.meet _ (singleton_nonempty i) hn
      have he : j = i := hj
      refine ⟨z,fun h => hz (t.single hi h),?_⟩
      rw [t.out _ hi,← he]; exact e
  · intro S hs a b i hi j hj
    have hp : S ⊆ ({x,y}ᶜ : Set V) := by
      intro k hk
      simp only [mem_compl_iff,mem_insert_iff,mem_singleton_iff]
      rintro (rfl|rfl) <;> contradiction
    obtain ⟨k,hk,sub⟩ := t.sect.top.maximal _ hp ((side_web _ _).mpr hs) ⟨i,hi⟩
    exact (t.same (hp hi) hk (sub hi)).trans (t.same (hp hj) hk (sub hj)).symm

end Rank2.Internal.Bag
