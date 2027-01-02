import NR15.Root.M1Paid

/-! Two-probe transfer through a rank-one interface. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Flag
open NR53 NR53.Skew Matrix Finset Schur
variable {F I H : Type} [Field F] [DecidableEq F] [DecidableEq I] [Fintype I]
  {K : Matrix I I F} {h : I → I}
  
  {S T Q U : Finset I}


variable {ρ : I → ℕ}
  {f g c d a b x y z w p q : I → F} {r s t : F} {i j : I}

namespace M1
open DNS DNS.Spine NR15.Run
variable {v : Seed F} {e : I → ℕ} {χ : I → Bool} {a : Address}
  {n m : ℕ} {l : Stack}

def join (u : Stack × Stack) := Stack.cat u.1 u.2
def inverse (x : Stack) (n : ℕ) : Mem ℕ :=
  NR53.scan (fun _ => 0) (fun i m => store m (x.2 i) i) n
def numbered (x : Stack) : Address := (x,inverse x x.1)

theorem inverse_at {S : Finset ℕ} (p : Stack.Lists l S) (b : m < n) (v : n ≤ l.1) :
    inverse l n (l.2 m) = m := by
  induction n with
  | zero => omega
  | succ n ih =>
    change store (inverse l n) (l.2 n) n (l.2 m) = _
    by_cases x : n = m
    · subst n; rw [store_same]
    have k : l.2 m ≠ l.2 n := fun e => x (p.inj (mem_range.mpr (by omega))
      (mem_range.mpr (by omega)) e.symm)
    rw [store_other _ _ k,ih (by omega) (by omega)]

theorem numbered_ok {S : Finset ℕ} (p : Stack.Lists l S) :
    Index (numbered l) l.1 := by
  have e : names (place (n:=l.1) (numbered l)) = S := by
    ext j
    constructor
    · intro a
      obtain ⟨i,_,rfl⟩ := mem_image.mp a
      exact p.get i.isLt
    intro a
    obtain ⟨i,m,rfl⟩ := p.exists a
    exact mem_image.mpr ⟨⟨i,m⟩,mem_univ _,rfl⟩
  exact ⟨by rw [e]; exact p, fun i => inverse_at p i.isLt le_rfl⟩

theorem cat_lt (l r : Stack) (b : m < l.1) :
    (Stack.cat l r).2 m = l.2 m := by
  suffices ∀ n, (Stack.put l r n).2 m = l.2 m from this r.1
  intro n
  induction n with
  | zero => rfl
  | succ n ih =>
    have v : m < (Stack.put l r n).1 := by rw [Stack.put_len]; omega
    exact (store_other _ _ v.ne).trans ih

theorem join_all (u : Stack × Stack) (p : Parts e S u)
    (d : Function.Injective e) :
    Stack.Lists (join u) (names e) := by
  have b := p.1.2.trans (card_image_of_injective _ d)
  have c := p.2.2.trans (card_image_of_injective _ d)
  refine ⟨?_,?_⟩
  · have t := Stack.Names.cat (e:=e) (x:=u.1) (y:=u.2) (S:=S) (T:=Sᶜ) p.1.1 p.2.1
    rw [union_compl] at t
    exact t
  rw [join,Stack.cat_len,b,c,names,card_add_card_compl,card_image_of_injective _ d,card_univ]

theorem join_lt (u : Stack × Stack) (p : Parts e S u) (d : Function.Injective e)
    (b : m < (join u).1) (v : (join u).2 m = e i) :
    m < u.1.1 ↔ i ∈ S := by
  constructor
  · intro q
    have t := p.1.get q
    unfold join at v
    rw [← cat_lt u.1 u.2 q,v] at t
    obtain ⟨j,n,b⟩ := mem_image.mp t; exact d b ▸ n
  intro t
  obtain ⟨j,y,k⟩ := p.1.exists (mem_image_of_mem _ t)
  exact (join_all u p d).inj (mem_range.mpr b)
    (mem_range.mpr (by rw [join,Stack.cat_len]; omega : j < (join u).1))
    (v.trans ((cat_lt _ _ y).trans k).symm) ▸ y

end M1
end NR15.Root.Flag
