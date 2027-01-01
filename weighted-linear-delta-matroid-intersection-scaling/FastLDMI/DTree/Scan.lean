import FastLDMI.DTree.Chunks

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.DTree
open Polar Bundle
noncomputable section

variable {V K I T : Type} [Field K] [Fintype V] [Fintype I] [Fintype T]
    [DecidableEq V] [DecidableEq I] [DecidableEq T] {g : V → I}
    {a : Heads g} {P : Family g K} {E : Matrix T T K}
    {F : Matrix T V K} {B : Matrix V V K} {f r : V → K} {h i : V}

/-! # A minimum-cardinality choice for a duplicated port table -/

open Arms.Dag MM Blocking.Emit
variable {j : I} {u : Index I} {v : Index V}


def forget {p : V → Prop} (v : Index (Subtype p)) : Result (List V) :=
  Seq.maps (fun i => ⟨i.val,steps [.read,.write]⟩) v.list

omit [DecidableEq V] [Fintype V] in
theorem forget_ok {p : V → Prop} (v : Index (Subtype p)) :
    (forget v).value.Nodup ∧ (∀ i, i ∈ (forget v).value ↔ p i) ∧
    (forget v).value.length = v.len ∧ (forget v).cost ≤ 3+11*v.len := by
  have t : (forget v).value = v.list.map Subtype.val ∧ (forget v).cost ≤ 3+11*v.len :=
    Seq.maps_le (T:=2) _ _ _ (fun _ => rfl) (fun _ => le_rfl)
  rw [t.1]
  refine ⟨v.nodup.map Subtype.val_injective,?_,List.length_map _,t.2⟩
  intro i
  rw [List.mem_map]
  exact ⟨fun ⟨_,_,e⟩ => e ▸ Subtype.property _,
    fun h => ⟨⟨i,h⟩,v.contains _,rfl⟩⟩

namespace Split
open Match

variable {x : Split g} {E : Matrix Bool Bool K} {F : Matrix Bool V K}
  {f : Access Bool V K}

omit [DecidableEq V] [Fintype I] in
theorem lengths (x : Split g) :
    (x.rows x.major).len+x.light.len = Fintype.card V := by
  rw [Index.length,Index.length]
  change Fintype.card (Part g x.major) + side g x.major = _
  rw [side_sub,Nat.add_sub_of_le (Fintype.card_subtype_le _)]

variable [DecidableEq K]

def scan (x : Split g) (f : Access Bool V K) :=
  let w := forget (x.rows x.major)
  let l := forget x.light
  let i := Seq.count w.value
  let j := Seq.count l.value
  let y := chunks [false,true] l.value f (j.value+1) (i.value+1) w.value
  (⟨y.value,w.cost+l.cost+i.cost+j.cost+y.cost+steps [
    .read,.read,.read,.read,.jump,.read,.read,.jump,.read,.jump,.read,.jump,
    .read,.read,.write,.write,.read,.read,.read,.read,.add,.read,.add,.read,
    .jump,.write]⟩ : Result (Option (Win Bool V)))

def scanFee (b n : ℕ) := 13000000000*(b+1)*(n+1)

private theorem fee {n a b i j y : ℕ}
    (p : a+b=n) (q : i ≤ 3+11*a) (s : j ≤ 3+11*b)
    (v : y ≤ limit b a) :
    i+j+(3+5*a)+(3+5*b)+y+26 ≤ scanFee b n := by
  subst n
  unfold limit at v
  unfold scanFee
  nlinarith [Nat.zero_le (a*b)]

omit [Fintype I] in
theorem scan_ok (x : Split g) (t : Alt E) (q : Alt B)
    (s : Serves f (copies (Port.hub a) E F B)) :
    Correct (copies (Port.hub a) E F B) univ univ (scan x f).value ∧
    (scan x f).cost ≤ scanFee (side g x.major) (Fintype.card V) := by
  let w := forget (x.rows x.major)
  let l := forget x.light
  obtain ⟨n,p,m,z⟩ := forget_ok (x.rows x.major)
  obtain ⟨b,u,k,y⟩ := forget_ok x.light
  have nd : (w.value ++ l.value).Nodup := by
    rw [List.nodup_append]
    refine ⟨n,b,fun i r j t e => ?_⟩
    subst i; exact (u j).mp t ((p j).mp r)
  have e : w.value.toFinset ∪ l.value.toFinset = univ := by
    ext i
    simp only [mem_union,List.mem_toFinset,mem_univ,iff_true]
    exact or_iff_not_imp_left.mpr (fun h => (u i).mpr (mt (p i).mpr h))
  have r : Exclusive (copies (Port.hub a) E F B) w.value.toFinset :=
    copy_exclusive E F B a _ (fun i h => (p i).mp (List.mem_toFinset.mp h))
  obtain ⟨a₀,v⟩ := chunks_ok (u:=[false,true]) (by simp) le_rfl nd
    (Nat.lt_succ_self _) r s (copies_alt _ t q _)
  have a₁ : [false,true].toFinset = univ := by ext i;cases i <;> simp
  rw [e,a₁] at a₀
  have a₂ : w.value.length+l.value.length = Fintype.card V :=
    (congrArg₂ (·+·) m k).trans x.lengths
  rw [← m] at z
  rw [← k] at y
  have a₃ := fee a₂ z y v
  dsimp only [scan]
  rw [Seq.count_eq,Seq.count_eq]
  refine ⟨a₀,?_⟩
  have p₀ : l.value.length = side g x.major := k.trans x.light.length
  exact a₃.trans (by rw [p₀])

end Split

end
end FastLDMI.DTree
