import FastLDMI.Audit.Sites.Live

/-!
The permission table is formed by a scalar loop. Each computed Boolean
selects one bit, and its actual per-entry charge contributes to elapsed
time. The finite-set filter below is only the denotation of this bit table.
-/

open Matrix Finset LDMI
namespace FastLDMI.Audit.Sites
open Arms Arms.Dag Arms.Coordinates

variable {V K : Type} [DecidableEq V] [Field K] {d : Axis V}
    {s u : Finset V} {h : V → V} {B : Matrix V V K} {f : V → K}
    {n k j m : ℕ}

open Arms.TJ
variable {N : List (Bundle V K)}
def allowRows (s D : Finset V) (m : V → V) (i : ℕ) :
    ℕ → List (Bundle V K) → Measured Bool
  | _,[] => ⟨false,steps [.read,.jump,.write]⟩
  | l,Z::N =>
    let stop := l+(Z.o.api.width+1)
    let part := steps [
      .read,.read,.jump,.read,.write,.read,.read,.add,.jump,.read,
      .read,.jump,.read,.read,.jump,.write,.read,.jump]
    if i < stop then
      if i = l then
        ⟨decide (Z.o.pivot ∉ erased D m s),
          part + steps [
      .read,.read,.jump,.read,.read,.jump,.read,.read,.jump,.read,
      .read,.jump,.write,.write]⟩
      else
        let t := liveRows s D m Z (l+Z.o.api.width-i)
        ⟨t.result,part+steps [
      .read,.read,.add,.add,.read,.jump,.write,.write]+t.time⟩
    else
      let t := allowRows s D m i stop N
      ⟨t.result,part+steps [.read,.jump,.write]+t.time⟩


omit [Field K] in
theorem allow_exact (s D : Finset V) (u : V → V) (i k : ℕ) (e : Ordered d N) :
    allowRows s D u i k N = Loom.allow d s D u i k (blocks N) := by
  induction N generalizing k with
  | nil => rfl
  | cons X N ih =>
    obtain ⟨a,b⟩ := Ordered.cons.mp e
    simp only [blocks,List.map_cons] at ih ⊢
    rw [allowRows,Loom.allow,ih _ b,live_exact _ _ _ _ a]
    rfl

def bitTable : (n : ℕ) → (Fin n → Measured Bool) → Measured (Fin n → Bool)
  | 0,_ => ⟨Fin.elim0,steps [.read,.read,.write]⟩
  | n+1,p =>
    let x := p 0
    let t := bitTable n (fun j => p j.succ)
    ⟨Fin.cons (α:=fun _ => Bool) x.result t.result,
        t.time + (steps [.read,.read,.jump,.read,.read,.jump,.write,.write] + x.time)⟩

theorem bitTable_exact (p : Fin n → Measured Bool) :
    bitTable n p = ⟨fun i => (p i).result,3 + ∑ i, (8 + (p i).time)⟩ := by
  induction n with
  | zero =>
    simp only [bitTable]
    congr 1
    funext i;exact Fin.elim0 i
  | succ n ih =>
    rw [bitTable,ih,Fin.sum_univ_succ]
    congr 1
    · funext i; cases i using Fin.cases <;> simp
    simp only [steps,List.length_cons,List.length_nil]
    omega

def openRows (s D : Finset V) (u : V → V) (N : List (Bundle V K)) (n : ℕ) :
    Measured (Finset (Fin n)) :=
  let w := bitTable n (fun i => allowRows s D u i.val 0 N)
  ⟨univ.filter (fun i => w.result i),w.time⟩

omit [Field K] in
theorem open_exact (s D : Finset V) (u : V → V) (n : ℕ) (v : Ordered d N) :
    openRows s D u N n = Loom.openSet d s D u (blocks N) n := by
  unfold openRows Loom.openSet
  rw [bitTable_exact]
  simp only [allow_exact s D u _ _ v]
  rfl

end FastLDMI.Audit.Sites
