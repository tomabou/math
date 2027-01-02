import NR15.Root.Factory

/-! Heavy-path decomposition with sparse bilateral adjacency. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.DNS.Spine
open NR53 NR15.Run Finset RangeCheck Chain
variable {F I H : Type} [Field F] [DecidableEq F] [DecidableEq I] [Fintype I]
  {K : Matrix I I F} {L : I → H} {e : I → ℕ} {χ : I → Bool}
  {a n b : ℕ} {i j : I} {S T : Finset I}
  {U : Bool → Finset ℕ} {k : Bool → ℕ} {r : Bool → Index}
  {d : Many.Sides Bank} {x : Surface F} {δ : I → Finset I}
  {h : I → I} {o : Mem ℕ}


def FreeAt (K : Matrix I I F) (h : I → I) (χ : I → Bool) (T : Finset I) (i : I) :=
  (∀ l ∈ T, K l (h i) = 0) ∨
    ∀ j ∈ T, h j = h i → χ (h i) = false ∧ χ j = false ∧
      ∃ q : F, ∀ l ∈ T, K l j = q*K l (h i)

def Taken (K : Matrix I I F) (h : I → I) (χ : I → Bool) (T S : Finset I) (a : ℕ) :=
  (a = 0 ∧ ∀ i ∈ T, i ∈ S ↔ FreeAt K h χ T i) ∨
  (a = 1 ∧ Path.RankOne K S (T \ S) ∧ 2*S.card ≤ T.card ∧ ∃ i ∈ S, χ i = true) ∨
  (a = 2 ∧ S = T ∧ ∀ i ∈ T, ∀ j ∈ T, h i = h j)

structure Slice (K : Matrix I I F) (h : I → I) (χ : I → Bool) (e : I → ℕ)
    (T S : Finset I) (u : ℕ × Stack) : Prop where
  ne : S.Nonempty
  side : S ⊆ T
  full : AllOrNone h S
  listed : Stack.Lists u.2 (S.image e)
  taken : Taken K h χ T S u.1

variable {p : AllOrNone h T} {y : ∀ i, h (h i) = h i}
  {D : Finset T}

theorem freeAt (p : AllOrNone h T) (y : ∀ i, h (h i) = h i) (i : T) :
    Free (within T K) (here T χ) (owner p y) i ↔ FreeAt K h χ T i.val := by
  unfold Free FreeAt
  apply or_congr
  · exact ⟨fun a j t => a ⟨j,t⟩,fun a j => a j j.property⟩
  constructor
  · intro l j t b
    obtain ⟨a,c,q,w⟩ := l ⟨j,t⟩ (Subtype.ext b)
    exact ⟨a,c,q,fun r m => w ⟨r,m⟩⟩
  intro l j t
  obtain ⟨a,c,q,w⟩ := l j j.property (congrArg Subtype.val t)
  exact ⟨a,c,q,fun r => w r r.property⟩

theorem rank_out (g : Path.RankOne (within T K) D Dᶜ) :
    Path.RankOne K (castOut D) (T \ castOut D) := by
  obtain ⟨a,b,w⟩ := g
  rw [← cast_compl]
  refine ⟨fun i => if m : i ∈ T then a ⟨i,m⟩ else 0,
    fun i => if m : i ∈ T then b ⟨i,m⟩ else 0,?_⟩
  intro i m j n
  obtain ⟨i,u,rfl⟩ := mem_image.mp m
  obtain ⟨j,v,rfl⟩ := mem_image.mp n
  simp only [dite_eq_left i.property,dite_eq_left j.property]
  exact w _ u _ v

theorem taken (g : Permit (within T K) (owner p y) (here T χ) D a) :
    Taken K h χ T (castOut D) a := by
  rcases g with ⟨rfl,v⟩|⟨rfl,w,b,i,m,q⟩|⟨rfl,rfl,t⟩
  · exact .inl ⟨rfl,fun i m => (mem_out ⟨i,m⟩).trans
      ((v ⟨i,m⟩).trans (freeAt p y _))⟩
  · exact .inr (.inl ⟨rfl,rank_out w.2.2.2,by simpa using b,i,(mem_out i).mpr m,q⟩)
  exact .inr (.inr ⟨rfl,cast_full _,fun i m j n =>
    congrArg Subtype.val (t ⟨i,m⟩ ⟨j,n⟩)⟩)

theorem cast_cross (x : Surface F) (D : Finset T) :
    cross x (here T χ) D = mass (weight x χ) (castOut D) *
      mass (weight x χ) (T \ castOut D) := by
  rw [← cast_compl,cross,mass,mass,mass,mass,cast_sum,cast_sum]
  rfl

end NR15.Root.DNS.Spine

