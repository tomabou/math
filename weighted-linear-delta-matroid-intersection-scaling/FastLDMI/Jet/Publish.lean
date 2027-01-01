import FastLDMI.Jet.Dyadic

open Matrix Finset LDMI
open scoped Matrix
namespace FastLDMI.Jet
open Global.Finder Heavy Drift
noncomputable section

variable {V K : Type} [Fintype V] [DecidableEq V] [Field K]
    {s : Slots V} {h i j k p y : V} {f g x : V → K} {B : Matrix V V K}
    {q : V → ℤ} {a : ℤ} {d : Finset V} {l m n L γ : ℕ}
    {w : Problem s B f h q a}
    {u : Record V K} {M : Machine V K} {J : List V}

variable {R b c b' c' : ℕ} {z₁ : First (F s B h f) R}
    {r : Guide s B f h u J}

variable {z z' : Rod V K} {P T D : List (Rod V K)}


def endpoint (h : V) (q : V → ℤ) (a : ℤ) (z : Rod V K) (l : ℕ) :=
  l = 0 ∧ (q z.start = q h ∨ q z.start = a)

instance (h : V) (q : V → ℤ) (a : ℤ) (z : Rod V K) (l : ℕ) :
    Decidable (endpoint h q a z l) := by unfold endpoint;infer_instance

def item (s : Slots V) (h : V) (q : V → ℤ) (a : ℤ) (z : Rod V K) (l : ℕ) :
    Heavy.Band V K :=
  if endpoint h q a z l then
    ⟨false,q z.start,q z.start,size l,z.key,z.coeff⟩
  else
    ⟨true,s.height z.stop,s.height z.start,size l,z.key,z.coeff⟩

theorem item_fields (s : Slots V) (h : V) (q : V → ℤ) (a : ℤ) (z : Rod V K) (l : ℕ) :
    let y := item s h q a z l
    y.bucket = size l ∧ y.key = z.key ∧ y.coeff = z.coeff := by
  dsimp [item]
  split <;> exact ⟨rfl,rfl,rfl⟩

theorem item_hit :
    (item s h q a z l).hit s q i ↔
      if endpoint h q a z l then q i = q z.start
      else s.height z.stop ≤ s.height i ∧ s.height i ≤ s.height z.start := by
  simp only [item,Band.hit];split <;> simp <;> omega

def publish (s : Slots V) (h : V) (q : V → ℤ) (a : ℤ) :
    ℕ → List (Rod V K) → List (Band V K)
  | _,[] => []
  | i,z::D => item s h q a z (min i D.length) :: publish s h q a (i+1) D

@[simp] theorem publish_length : (publish s h q a l D).length = D.length := by
  induction D generalizing l with
  | nil => rfl
  | cons z D ih => rw [publish,List.length_cons,List.length_cons,ih]

theorem place {x : Band V K} (v : x ∈ publish s h q a l D) :
    ∃ P z T, D = P ++ z :: T ∧ x = item s h q a z (min (l+P.length) T.length) := by
  induction D generalizing l with
  | nil => simp [publish] at v
  | cons z D ih =>
    rw [publish] at v
    rcases List.mem_cons.mp v with rfl|e
    · exact ⟨[],z,D,rfl,rfl⟩
    obtain ⟨P,y,T,rfl,b⟩ := ih e
    exact ⟨z::P,y,T,rfl,by rw [b,List.length_cons,show l+1+P.length = l+(P.length+1) by omega]⟩


end
end FastLDMI.Jet
