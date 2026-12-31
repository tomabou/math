import Rank2.Forest.Retain

/-!
# Keeping the results of independent nonuniform computations
A list of heterogeneous subproblems returns a nested tuple of their
output registers. Later code may access them by static projections.
The exact sum of the component budgets is charged.
-/
set_option autoImplicit false
noncomputable section
namespace Rank2.Forest
open Code Run
open scoped Classical

structure Vault {I : Type} (L : I → Type) (V : I → Wire) (l : List I) where
  wire : Wire
  get : ∀ i, i ∈ l → L i × Code wire (V i)

variable {I K : Type} {L : I → Type} {V : I → Wire} {l : List I} {i : I} {A : Wire}

def Vault.blank (L : I → Type) (V : I → Wire) (A : Wire) : Vault L V [] :=
  ⟨A,fun _ hi => (List.not_mem_nil hi).elim⟩

def Vault.push (v : Vault L V l) (t : L i) : Vault L V (i::l) where
  wire := Both (V i) v.wire
  get := fun j hj =>
    if he : j = i then he.symm ▸
      (t,Code.fst (A := V i) (B := v.wire))
    else
      let u := v.get j ((List.mem_cons.mp hj).resolve_left he)
      (u.1,.seq .snd u.2)

def Flow.vault (f : ∀ i, Flow A (fun _ : L i => V i)) :
    ∀ l : List I, Flow A (fun v : Vault L V l => v.wire)
  | [] => .send (Vault.blank L V A) .arg
  | i::l => (f i).retain.bind fun t =>
    ((Flow.after .fst (Flow.vault f l)).save .snd).bind fun v =>
      .send (v.push t) .arg

variable [Field K] [DecidableEq K] {g : Gauge K} {a : A K} {h : ℕ}
    {v : Vault L V l} {x : v.wire K} {t : L i} {y : V i K}
    {P : ∀ i, L i → V i K → Prop}

def Stored (g : Gauge K) (P : ∀ i, L i → V i K → Prop) (v : Vault L V l)
    (x : v.wire K) :=
  ∀ j hj, ∃ z, Meets ((v.get j hj).2.run (height g) x) z 0 0 ∧ P j (v.get j hj).1 z

theorem Stored.push (hv : Stored g P v x) (ht : P i t y) :
    Stored g P (v.push t) (y,x) := by
  intro j hj
  by_cases he : j = i
  · subst j
    simp only [Vault.push]
    exact ⟨_,⟨rfl,le_rfl,le_rfl⟩,ht⟩
  · have ha := (List.mem_cons.mp hj).resolve_left he
    obtain ⟨z,hz,hp⟩ := hv j ha
    simp only [Vault.push,dite_eq_right he]
    exact ⟨_,seq_meets (show Meets (Code.snd.run (height g) (y,x)) x 0 0 from
      ⟨rfl,le_rfl,le_rfl⟩) hz,hp⟩

theorem Arrives.vault {w : I → ℕ} {f : ∀ i, Flow A (fun _ : L i => V i)}
    (hf : ∀ i, Arrives g (f i) a (P i) (w i) h) (l : List I) :
    Arrives g (Flow.vault f l) a (Stored g P) (l.map w).sum h := by
  induction l with
  | nil =>
    exact Arrives.send ⟨rfl,Nat.zero_le _,Nat.zero_le _⟩
      (fun _ he => (List.not_mem_nil he).elim)
  | cons i l ih =>
    rw [Flow.vault,List.map_cons,List.sum_cons]
    refine (Arrives.bind (v := (l.map w).sum) (b := h) (hf i).retain ?_).weaken
      le_rfl (by omega)
    rintro t ⟨a',y⟩ ⟨ha,ht⟩
    change a' = a at ha
    subst a'
    have hp : Meets ((Code.fst (A := A) (B := V i)).run (height g) (a,y)) a 0 0 :=
      ⟨rfl,le_rfl,le_rfl⟩
    have hq : Meets ((Code.snd (A := A) (B := V i)).run (height g) (a,y)) y 0 0 :=
      ⟨rfl,le_rfl,le_rfl⟩
    have he := (Arrives.after hp ih).save hq
    refine (Arrives.bind (v := 0) (b := 0) he ?_).weaken (by omega) (by omega)
    rintro v ⟨z,x⟩ ⟨hz,hv⟩
    change z = y at hz
    subst z
    exact Arrives.send ⟨rfl,le_rfl,le_rfl⟩ (hv.push ht)

end Rank2.Forest
