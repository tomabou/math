import FastLDMI.Audit.Sites.StampedScan
import FastLDMI.Audit.Sites.Fresh

/-!
Both leaf and survey sites now come with concrete arrays. Splicing
copies each list prefix at its old charge, with the same number of
references per site. Only the representation behind a reference has
changed. The equivalence holds before imposing regularity conditions.
-/

open Matrix Finset LDMI
namespace FastLDMI.Audit.Sites
open Arms Arms.Dag Arms.Coordinates

variable {V K : Type} [DecidableEq V] [Field K] {d : Axis V}
    {s u : Finset V} {h : V → V} {B : Matrix V V K} {f : V → K}
    {n k j m : ℕ}

open Sparse Arms.DNS
variable {L P R : List (Card V K)} {l : List V} {z : Buffer V}

def joinKeys (P L R : List (Card V K)) :=
  let a := paste R L
  let b := paste a.result P
  (⟨b.result,a.time+b.time+steps [.read,.jump,.read,.jump,.write]⟩ :
    Measured (List (Card V K)))

omit [DecidableEq V] [Field K] in
theorem joinKeys_exact (P L R : List (Card V K)) :
    let x := joinKeys P L R
    let y := splice (labels P) (labels L) (labels R)
    labels x.result = y.result ∧ x.time = y.time := by
  simp [joinKeys,labels,splice,paste_result,paste_time]

omit [Field K] in
theorem Cards.join (p : Cards P) (q : Cards L) (r : Cards R) :
    Cards (joinKeys P L R).result := by
  simpa only [Cards,joinKeys,paste_result,List.forall_mem_append,and_assoc] using And.intro p (And.intro q r)

variable [DecidableEq K]

mutual
inductive FreshKeys (z : Buffer V) (h : V → V) (B : Matrix V V K) (k : ℕ) :
    List V → List (Card V K) → ℕ → Prop
  | empty : FreshKeys z h B k [] [] emptyFee
  | init {v l P m} :
      ChainKeys z h B k (v :: l) (partners h (v :: l)).result v (v :: l)
        (Seg.prepare B (v :: l) v k (v :: l)).result P m →
      FreshKeys z h B k (v :: l) P
        (startFee+(partners h (v :: l)).time+(Seg.prepare B (v :: l) v k (v :: l)).time+m)

inductive ChainKeys (z : Buffer V) (h : V → V) (B : Matrix V V K) (k : ℕ) :
    List V → (V → V) → V → List V → Seg V → List (Card V K) → ℕ → Prop
  | leaf {xs mate v l T} : l.length ≤ 2 →
      ChainKeys z h B k xs mate v l T [(keyLeaf K z v l).result] (keyLeaf K z v l).time
  | split {xs mate v l T} {c : Measured (Fork V K)} {P a L R j b m} :
      2 < l.length → c = cut B mate xs k v l T →
      PourKeys z h B c.result.left c.result.column P a j →
      FreshKeys z h B k a.rows L b →
      ChainKeys z h B k xs mate v c.result.right c.result.root R m →
      ChainKeys z h B k xs mate v l T (joinKeys P L R).result
        (recurseFee+c.time+j+b+m+(joinKeys P L R).time)
end

theorem fresh_keys (z : Buffer V) {D : List (Label V K)} (q : FreshRows h B k l D m) :
    ∃ P, FreshKeys z h B k l P m ∧ labels P = D := by
  induction q using FreshRows.rec (motive_2 := fun xs mate v l T D m _ =>
    ∃ P, ChainKeys z h B k xs mate v l T P m ∧ labels P = D) with
  | empty => exact ⟨_,.empty,rfl⟩
  | init _ ih =>
    obtain ⟨P,t,rfl⟩ := ih
    exact ⟨_,.init t,rfl⟩
  | @leaf xs mate v l T e =>
    rw [← (keyLeaf_exact K z v l).2.2]
    exact ⟨_,.leaf e,congrArg (· :: []) (keyLeaf_exact K z v l).2.1⟩
  | split e w r _ _ g p =>
    obtain ⟨P,a,i,rfl,rfl⟩ := pour_keys z r
    obtain ⟨L,u,rfl⟩ := g
    obtain ⟨R,v,rfl⟩ := p
    rw [← (joinKeys_exact P L R).2]
    exact ⟨_,.split e w i u v,(joinKeys_exact _ _ _).1⟩

theorem FreshKeys.exact (q : FreshKeys z h B k l P m) :
    FreshRows h B k l (labels P) m ∧ Cards P := by
  induction q using FreshKeys.rec (motive_2 := fun xs mate v l T P m _ =>
    ChainRows h B k xs mate v l T (labels P) m ∧ Cards P) with
  | empty => exact ⟨.empty,by simp [Cards]⟩
  | init _ ih => exact ⟨.init ih.1,ih.2⟩
  | @leaf xs mate v l T e =>
    obtain ⟨a,b,t⟩ := keyLeaf_exact K z v l
    rw [t]
    refine ⟨?_,List.forall_mem_cons.mpr ⟨a,by simp⟩⟩
    simp only [labels,List.map_cons,List.map_nil,b]
    exact .leaf e
  | split e w r _ _ g p =>
    rw [(joinKeys_exact _ _ _).1,(joinKeys_exact _ _ _).2]
    obtain ⟨i,v,_⟩ := r.exact
    exact ⟨.split e w i g.1 p.1,v.join g.2 p.2⟩

end FastLDMI.Audit.Sites
