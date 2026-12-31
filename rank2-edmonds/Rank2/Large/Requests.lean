import Rank2.Large.Order
import Rank2.Large.Dispatch

/-! A complete batch scan. The first failing address is kept while
the successful groups in the batch contribute their equations. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Large.Site
open Matrix Finset Module Run Code Bank LevelKernels

variable {d m a b h l s f v : ℕ} {I J K O B T : Type} [Field K] [DecidableEq K]
  [Fintype I] [Online.Address I] [Fintype J] [Online.Address J] [Fintype O] [Online.Address O] [Fintype B] [Online.Address B] [Fintype T] [Online.Address T]
  [DecidableEq B] [DecidableEq I] [DecidableEq J]
  {g : Gauge K} {z : Fin d → K} {p : Zones (Fin m)} {e : Epoch m J K}
  {α : Site m I J} {x : Snapshot α K} {D : Finset (Fin m)}
  {E : Finset (Line m)} {U : Finset J} {P Z C : Matrix (Line m) (Line m) K}
  {L : Matrix O (Line m) K} {u : LevelKernels d m a s T}
  {y : Shelf B T K m s} {S : B → Finset T} {R : Matrix (Line m) T K}
  {V V' : Submodule K (Line m → K)}

abbrev Failure (m : ℕ) (O : Type) := Option (Fin m × O)

def Reviewed (p : Zones (Fin m)) (e : Epoch m J K) (C Z : Matrix (Line m) (Line m) K)
    (L : Matrix O (Line m) K) (V : Submodule K (Line m → K)) (D : Finset (Fin m)) :
    Failure m O → Prop
  | none => ∀ i ∈ D, Credit p C e.rhs Z L V i
  | some (i,k) => Fails p i k e C Z L

def combine : Failure m O → Failure m O → Failure m O
  | some i,_ => some i
  | none,j => j

omit [Fintype J] [Online.Address J] [DecidableEq J] [DecidableEq K] [Online.Address O] in
theorem Reviewed.both {A : Finset (Fin m)} {o o' : Failure m O}
    (h : Reviewed p e C Z L V A o) (h' : Reviewed p e C Z L V' D o')
    (hv : V ≤ V') : Reviewed p e C Z L V' (A ∪ D) (combine o o') := by
  cases o with
  | some k => exact h
  | none =>
    cases o' with
    | some k => exact h'
    | none =>
      intro i hi
      exact Or.elim (mem_union.mp hi) (fun hx => (h i hx).grow hv) (h' i)

omit [Fintype J] [Online.Address J] [DecidableEq J] [DecidableEq K] [Online.Address O] in
theorem Reviewed.single {i : Fin m} {k : Option O}
    (h : Checked p e C Z L V i k) : Reviewed p e C Z L V {i} (k.map (Prod.mk i)) := by
  cases k with
  | none =>
    intro j hj
    obtain rfl := mem_singleton.mp hj
    exact h
  | some k => exact h

abbrev BatchStatus (B : Type) (m : ℕ) (O : Type) := Labels B m × Failure m O

def labels {D : Finset (Fin m)} (k : List D) := k.toFinset.image Subtype.val

theorem labels_cons {i : D} {k : List D} : labels (i::k) = {i.val} ∪ labels k := by
  simp [labels]

@[simp] theorem labels_all (D : Finset (Fin m)) :
    labels (Online.ordered (univ : Finset D)) = D := by
  ext i; simp [labels]

def requests (u : LevelKernels d m a s T) (p : Zones (Fin m))
    (D : Finset (Fin m)) (E : Finset (Line m)) (U : Finset J) (O : Type) [Fintype O] [Online.Address O]
    (A : Finset (Line m)) :
    List D → Labels B m →
      Flow (Queue d m s B T O A E U) (Queue d m s B T O A E U) (BatchStatus B m O)
  | [],J₀ => .ret (J₀,none)
  | i::k,J₀ => (dispatch u p D E U O A i J₀).bind fun r =>
      (requests u p D E U O A k r.1).map fun r' =>
        (r'.1,combine (r.2.map (Prod.mk i.val)) r'.2)

set_option maxHeartbeats 550000 in

omit [Online.Address I] [Online.Address T] in
theorem requests_ok (hs : Reach.Structure) (hr : u.Ready g b v z R)
    (hp : Prepared u p e x D E U P Z L g f h l v)
    (hy : y.Ready g u.N v R p S) (hy' : Recorded e y.V) (k : List D) :
    ∃ y' : Shelf B T K m s, ∃ o,
      y.Grows y' ∧ y'.Ready g u.N v R p S ∧ Recorded e y'.V ∧
      Reviewed p e x.center Z L y'.V (labels k) o ∧
      Flow.Holds (requests u p D E U O (covered p D) k y.J) (height g)
        (y.tape,x.input L z (covered p D) E U P,PutMask.bits p.active)
        (y'.tape,x.input L z (covered p D) E U P,PutMask.bits p.active)
        (y'.J,o) (k.length*requestCost u f (Fintype.card B) + Shelf.tally u.N u.t a S S y y')
        (requestPeak u b h v) := by
  induction k generalizing y with
  | nil =>
    refine ⟨y,none,.refl _,hy,hy',?_,?_⟩
    · intro i hi; simp [labels] at hi
    · rw [requests]
      exact Flow.Holds.weaken (Flow.ret_spec _ _ _) (Nat.zero_le _) (Nat.zero_le _)
  | cons i k ih =>
    obtain ⟨y₁,o₁,hg₁,h₁,h₁',ht₁,hw₁⟩ := dispatch_ok hs hr hp hy hy' i
    obtain ⟨y₂,o₂,hg₂,h₂,h₂',ht₂,hw₂⟩ := ih h₁ h₁'
    rw [requests,labels_cons]
    refine ⟨y₂,_,hg₁.trans hg₂,h₂,h₂',(Reviewed.single ht₁).both ht₂ hg₂.sub,
      Flow.Holds.weaken (Flow.Holds.bind hw₁ (hw₂.map fun r =>
        (r.1,combine (o₁.map (Prod.mk i.val)) r.2))) ?_ (by omega)⟩
    rw [List.length_cons,Nat.succ_mul]
    have hh := Shelf.tally_chain u.N u.t a S hg₁ hg₂
    omega

end Rank2.Large.Site
