import Rank2.Forest.Vault
import Rank2.Forest.Forecast

/-! Independent subproblems in a balanced product of heterogeneous
wires. Each leaf stores at most one occupied label. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Forest
open Code Run
open scoped Classical
variable {I K : Type} {L : I → Type} {V : I → Wire} {l : List I} {i : I} {A : Wire}

namespace Vault

def cut (l : List I) := l.length/2
abbrev earlier (l : List I) := l.take (cut l)
abbrev later (l : List I) := l.drop (cut l)

theorem rest {j : I} (hj : j ∈ l) (he : j ∉ earlier l) : j ∈ later l := by
  have hs : j ∈ earlier l ++ later l := by rw [List.take_append_drop];exact hj
  exact (List.mem_append.mp hs).resolve_left he

def combine (x : Vault L V (earlier l)) (y : Vault L V (later l)) : Vault L V l where
  wire := Both x.wire y.wire
  get j hj :=
    if he : j ∈ earlier l then
      let t := x.get j he
      (t.1,Code.seq .fst t.2)
    else
      let t := y.get j (rest hj he)
      (t.1,Code.seq .snd t.2)

def skeleton (A : Wire) (V : I → Wire) : ℕ → List I → Wire
  | 0,[] => A
  | 0,i::_ => Both (V i) A
  | h+1,l => Both (skeleton A V h (earlier l)) (skeleton A V h (later l))

end Vault

open Vault

def Flow.tower (f : ∀ i, Flow A (fun _ : L i => V i)) :
    ℕ → ∀ l : List I, Flow A (fun v : Vault L V l => v.wire)
  | 0,l => Flow.vault f l
  | h+1,l => (Flow.tower f h (earlier l)).retain.bind fun i =>
    ((Flow.after .fst (Flow.tower f h (later l))).save .snd).bind fun j =>
      .send (Vault.combine i j) .arg

def Flow.balanced (f : ∀ i, Flow A (fun _ : L i => V i)) (l : List I) :
    Flow A (fun v : Vault L V l => v.wire) :=
  Flow.tower f (levels l.length) l

variable [Field K] [DecidableEq K] {g : Gauge K} {a : A K} {h : ℕ}
    {P : ∀ i, L i → V i K → Prop}
    {v : Vault L V (earlier l)} {w : Vault L V (later l)} {x : v.wire K} {y : w.wire K}

theorem Stored.combine (hv : Stored g P v x) (hw : Stored g P w y) :
    Stored g P (Vault.combine v w) (x,y) := by
  intro i hi
  by_cases he : i ∈ earlier l
  · obtain ⟨z,hz,hp⟩ := hv i he
    simp only [Vault.combine,dite_eq_left he]
    exact ⟨_,seq_meets (show Meets (Code.fst.run (height g) (x,y)) x 0 0 from
      ⟨rfl,le_rfl,le_rfl⟩) hz,hp⟩
  obtain ⟨z,hz,hp⟩ := hw i (rest hi he)
  simp only [Vault.combine,dite_eq_right he]
  exact ⟨_,seq_meets (show Meets (Code.snd.run (height g) (x,y)) y 0 0 from
    ⟨rfl,le_rfl,le_rfl⟩) hz,hp⟩

variable {bill : I → ℕ} {f : ∀ i, Flow A (fun _ : L i => V i)}

theorem Arrives.tower
    (hf : ∀ i, Arrives g (f i) a (P i) (bill i) h) (d : ℕ) (l : List I) :
    Arrives g (Flow.tower f d l) a (Stored g P) (l.map bill).sum h := by
  induction d generalizing l with
  | zero => rw [Flow.tower];exact Arrives.vault hf _
  | succ d ih =>
    rw [Flow.tower]
    have hw : ((earlier l).map bill).sum + ((later l).map bill).sum = (l.map bill).sum := by
      rw [← List.sum_append,← List.map_append,List.take_append_drop]
    refine (Arrives.bind (v:=((later l).map bill).sum) (b:=h)
      (ih (earlier l)).retain ?_).weaken hw.le (by omega)
    rintro u ⟨a',x⟩ ⟨ha,hx⟩
    change a'=a at ha
    subst a'
    have hp : Meets ((Code.fst (A:=A) (B:=u.wire)).run (height g) (a,x)) a 0 0 :=
      ⟨rfl,le_rfl,le_rfl⟩
    have hq : Meets ((Code.snd (A:=A) (B:=u.wire)).run (height g) (a,x)) x 0 0 :=
      ⟨rfl,le_rfl,le_rfl⟩
    have hs := (Arrives.after hp (ih (later l))).save hq
    refine (Arrives.bind (v:=0) (b:=0) hs ?_).weaken (by omega) (by omega)
    rintro v ⟨x',y⟩ ⟨hr,hy⟩
    change x'=x at hr
    subst x'
    exact Arrives.send ⟨rfl,le_rfl,le_rfl⟩ (hx.combine hy)

theorem Arrives.balanced
    (hf : ∀ i, Arrives g (f i) a (P i) (bill i) h) (l : List I) :
    Arrives g (Flow.balanced f l) a (Stored g P) (l.map bill).sum h :=
  tower hf _ l

end Rank2.Forest

