import Rank2.OnlineStrips.Blob
import Rank2.UniformForest.All

/-! An array indexed by physical roots. Every query is a single
vector read. The tagged payload stores both the stamp and the
compressed list for that root. -/
set_option autoImplicit false
set_option maxHeartbeats 640000
set_option maxRecDepth 8192

namespace Rank2.OnlineStrips
open Forest Forest.Space Online UniformForest UniformForest.Queue OnlineFrame
variable {m p n a b c d w h : ℕ} {I J T : Type} {A B : Wire} {Y Z : Memory m p}
  {e : I → Line m} {q : T → Line m}

variable [Fintype I] {s : Curtain Y e}
open Frame Canvas

open UniformDense (fill)

abbrev Directory (s : Curtain Y e) := ∀ o : Ref Y, Blob s o

namespace Directory

theorem ref_eq (t u : Ref Y) (h : t.root = u.root) : t = u := by
  have hh := (t.same u).mp h
  have hu (g : Guard Y.nodes) (v : Y.nodes) : g.fits v ↔ v = g.spec :=
    ⟨(Classical.choose_spec g.unique).2 _,fun hv => hv.symm ▸ (Classical.choose_spec g.unique).1⟩
  have hw : t.job.fits = u.job.fits := funext fun v =>
    propext ((hu _ v).trans ((congrArg (v = ·) hh).to_iff.trans (hu _ v).symm))
  rcases t with ⟨t,⟨a,_⟩,_⟩
  rcases u with ⟨u,⟨b,_⟩,_⟩
  change t=u at h
  change a=b at hw
  cases h
  cases hw
  rfl

abbrev Cell (s : Curtain Y e) := Option ((j : Ref Y) × Blob s j)

variable (x : Layout Y) (k : Columns e) (v : Headers s.panels c b)

@[macro_inline] def entry (i : Fin m) : Run (Cell s) :=
  if h : x.occupied i = true then
    let j := x.ofRoot i h
    let a := Ticket.make x j k (v j)
    let b := Blob.load x j a.val
    .step (some ⟨j,b.val⟩) (a.work+b.work+128)
  else .step none 64

def Present (a : Vector (Cell s) m) :=
  ∀ o : Ref Y, ∃ z, a.get o.root = some ⟨o,z⟩

theorem exists_entry : Present (fill (entry x k v)).val := by
  intro o
  rw [Measure.value,entry]
  have ho : x.occupied o.root = true := by rw [o.ok];exact x.here _
  rw [dite_eq_left ho]
  dsimp only [Run.step]
  rw [ref_eq (x.ofRoot o.root ho) o rfl]
  exact ⟨_,rfl⟩

@[macro_inline] def read (a : Vector (Cell s) m) (h : Present a) :
    Directory s := by
  intro o
  have ho : (a.get o.root).isSome := by
    obtain ⟨z,hz⟩ := h o
    simp [hz]
  let t := (a.get o.root).get ho
  have ht : t.1 = o := by
    obtain ⟨z,hz⟩ := h o
    simp [t,hz]
  exact Eq.mp (congrArg (Blob s) ht) t.2

@[macro_inline] def make : Run (Directory s) :=
  let t := fill (entry x k v)
  .step (read t.val (exists_entry x k v)) (t.work+48)

theorem idle : Names.Idle (UniformForest.Reader.positions Y) (entry x k v) := by
  intro i hi
  have hn : ¬(x.occupied i = true) := mt (x.occupied_iff i).mp hi
  simp only [entry,dite_eq_right hn,Run.step]
  exact ⟨by decide,trivial⟩

theorem group (j : Y.nodes) :
    (entry x k v (atRoot Y j)).work ≤
      320*(Fintype.card I+1)+Blob.unitFee m*Fintype.card (Slots (Y.forest.set j) e) := by
  rw [entry,dite_eq_left (x.here j)]
  let o := x.ofRoot (atRoot Y j) (x.here j)
  have h₁ := (Ticket.price x o k (v o)).1
  have h₂ := (Blob.charge x o (Ticket.make x o k (v o)).val).1
  have ho : o.idx = j := x.taken j
  rw [ho] at h₂
  dsimp only [Run.step,o] at *
  omega

def price (m n : ℕ) := 10000*limit (2*m)*(m+1)*(n+1)

theorem fee :
    (make x k v).work ≤ price m (Fintype.card I) ∧ (make x k v).peak = 0 := by
  refine ⟨?_,rfl⟩
  have hi := (idle x k v).work
  have hz := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => group x k v i)
  rw [Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul,Nat.cast_id,
    Finset.card_univ,← Finset.mul_sum] at hz
  have ht : (∑ i : Y.nodes, Fintype.card (Slots (Y.forest.set i) e)) ≤ Fintype.card I :=
    total_bound _ _ Y.cover.apart
  have hc : Fintype.card Y.nodes ≤ m := (Fintype.card_le_of_injective _
    (distinct_roots Y)).trans_eq (Fintype.card_fin _)
  change (fill (entry x k v)).work+48 ≤ _
  have hm := hz.trans (Nat.add_le_add (Nat.mul_le_mul_right _ hc)
    (Nat.mul_le_mul_left _ ht))
  have hi' := hi.trans (Nat.add_le_add_right hm _)
  refine (Nat.add_le_add_right hi' _).trans ?_
  unfold price Blob.unitFee
  have hp : 1 ≤ limit (2*m) := by unfold limit;omega
  nlinarith [Nat.mul_le_mul_right ((m+1)*(Fintype.card I+1)) hp,
    Nat.zero_le (m*Fintype.card I)]

end Directory
end Rank2.OnlineStrips
