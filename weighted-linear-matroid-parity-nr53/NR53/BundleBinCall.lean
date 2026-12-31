import NR53.BundleOutlineShort
import NR53.BundleAddCost

/-! Physical inputs and constant-time projection of a short list from the indexed old snapshot. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Reserve.Bundle
open NR53.Reserve.Splice
open Front Panel Scope OrderTree
variable {F X : Type} [Field F] [DecidableEq F] {I : Type*} {T : I → ℝ}
  {n m i j k : ℕ}
variable {x : I → X} {B : I → Data F} {N K J ℓ : I → ℕ}
  {V : I → Plate F} {D : I → Ids} {Q : I → Index} {Y : I → Stick F}
variable {S : I → Strip F}
open NR53.Front.Look
variable {E : I → Keys} {R : I → Reserve.Dir} {A : I → Mem ℕ} {P : I → ℕ}
variable {U : I → Tablet F}
variable {L : I → Union.Links} {A₀ : I → Bool}
variable {a : Data F} {p p' : Tablet F} {q : Index} {t : ℕ}
  {d₀ d₁ : Ids} {D' : I → Ids} {U' : I → Tablet F} {L₀ : I → ℕ}
variable {r : Tablet F} {bit : Bool} {W : I → Tablet F}
variable {z : Agenda} {u : Inbox} {s : Sides} {g : OrderTree.Log.Book}
variable {h : Splice.Settings F} {f f' : LineUp F} {ℓ₀ : ℕ} {τ : ℝ}
variable {M : I → Splice.Settings F} {E₁ E₂ : I → LineUp F} {R₁ R₂ : I → ℕ}
variable {f'' : LineUp F} {l c e m₀ : ℕ} {L₁ : I → ℕ}
variable {j₁ i₁ t₁ : X → ℕ} {p₁ : X → Pane F}
variable {D₀ : I → ShiftSource F}
variable {Y₀ Y₁ : Mem Bool} {o : Office F} {g₀ : Bins} {d : Ids} {u₀ u₁ : Agenda}
variable {C : I → Reserve.Config F} {ZZ : I → Pause F} {A₂ : I → Sides} {b₀ : X → Mem ℕ} {g₁ : X → OrderTree.Log.Book}
variable {ρ₀ ρ₁ : Bool} {k' t' : ℕ} {y₀ y₁ : LineUp F}
variable {b : Directory} {B₀ : I → Directory} {E₃ : I → LineUp F} {s' : Sides}
variable {ptr : Head.Pointers} {u₀' : Shelf} {q₁ : Index}
variable {Z : I → Mem Bool} {A₁ : I → Inbox} {c₀ : X → Reserve.Config F}
variable {v₀ : X → Badge} {r₀ : X → Mem ℕ} {e₀ : X → Reserve.Event} {b₂ : X → Mem Bool}
  {h₀ : X → Inbox} {y₂ : X → ℕ} {b₃ : X → Data F} {m₂ : X → Splice.Settings F}
open Finset
variable {q₂ : Index} {u₂ : ℕ → ℕ × ℕ}
variable {dₐ : Alarm.Record} {Dₐ : I → Alarm.Record} {Wₐ : I → Shelf}
variable {dᵦ : Ids} {j₂ : ℕ} {rᵦ : Mem ℕ}

abbrev RankInput (F : Type) :=
  (PriorInput F × Directory) × (Mem ℕ × Index) × Mem Bool × Head.Pointers

def rankInput (a : Data F) (m : Manual F) (v : Plate F) (l d : ℕ)
    (s : Pause F) (i : ℕ) (b : Directory) (top : Mem ℕ) (lit : Index) (f : Mem Bool)
    (ptr : Head.Pointers) : RankInput F :=
  ((priorInput a m v l d s i,b),(top,lit),f,ptr)

def small (z : RankInput F) : Ids :=
  shortList z.2.1.1 z.1.1.2.1.1.1.2.1.1.2 z.2.1.2 z.1.1.2.2

def asRequest (z : RankInput F) : Request F :=
  let m := z.1.1.1.1.1.2
  let i := z.1.1.2.2
  let s := z.1.1.2.1
  ((z.1.1.1.1.1.1,priorMap m s i),z.1.1.1.1.2,(z.1.2,s),
    (z.1.1.1.2,small z),m.1.2,i,z.2.2.1)

def preface (z : RankInput F) :=
  (asRequest z,enroll z.1.2 z.1.1.2.1.2 (small z),z.2.2.2)

def withPull (z : Pause F × Sides × Head.Pointers) :=
  (z.1,Head.pullBack z.2.1 z.1.2 z.2.2)

theorem fixed_small : Fixed F (small (F:=F)) := by
  have v := Fixed.var (X:=RankInput F) (F:=F)
  have i := v.fst.fst.snd.snd
  have p := v.fst.fst.snd.fst.fst.fst.snd.fst.fst.snd
  exact (fixed_enter (fixed_enter (fixed_enter (v.snd.fst.snd.get i) i)
    (v.snd.fst.fst.get i)) (p.get i)).fst

theorem fixed_asRequest : Fixed F (asRequest (F:=F)) := by
  have v := Fixed.var (X:=RankInput F) (F:=F)
  have m := v.fst.fst.fst.fst.fst.snd
  have y := v.fst.fst.snd
  have p := v.fst.fst.fst
  exact (p.fst.fst.fst.pair (fixed_priorMap m y.fst y.snd)).pair
    (p.fst.snd.pair ((v.fst.snd.pair y.fst).pair
      ((p.snd.pair fixed_small).pair (m.fst.snd.pair (y.snd.pair v.snd.snd.fst)))))

theorem fixed_pull_out : Fixed F (withPull (F:=F)) :=
  Fixed.left.pair (Head.fixed_pull Fixed.right.fst Fixed.left.snd Fixed.right.snd)

/-! Apply a program to the selected input and reconcile the charged enrollment cursors on return. -/
theorem preface_code (F : Type) [Field F] [DecidableEq F] :
    ∃ (p : Code F (RankInput F) (Request F × Sides × Head.Pointers)) (K : ℕ),
    ∀ z, (p.run z).1 = preface z ∧ (p.run z).2 ≤ K*((small z).1+1) := by
  let T := fun z : RankInput F => (((small z).1+1:ℕ):ℝ)
  have h : Budget T := fun z => by simp [T]
  have y := Paid.input (F:=F) (a:=id (α:=RankInput F)) (T:=T)
  have u := paid_enroll y.fst.snd y.fst.fst.snd.fst.snd (fixed_small.paid _ h) h
    (fun z => by simp [T])
  have p : Paid F id preface T :=
    (fixed_asRequest.paid _ h).pair (u.pair y.snd.snd.snd)
  obtain ⟨z,K,r⟩ := p
  refine ⟨z,K,fun i => ⟨(r i).1,?_⟩⟩
  exact_mod_cast (show ((z.run i).2:ℝ) ≤ (K:ℝ)*(((small i).1+1:ℕ):ℝ) from (r i).2)

theorem call_code (p : Code F (Request F) (Pause F)) :
    ∃ (q : Code F (RankInput F) (Pause F × Head.Pointers)) (K : ℕ),
    ∀ z, let u := p.run (asRequest z)
         (q.run z).1 = withPull (u.1,(preface z).2) ∧
         (q.run z).2 ≤ u.2 + K*((small z).1+1) := by
  obtain ⟨a,C,out⟩ := preface_code F
  obtain ⟨D,b,r⟩ := fixed_pull_out (F:=F)
  refine ⟨(a.seq (((Code.fst.seq p).pair Code.snd))).seq b,C+D,?_⟩
  intro z
  have f := r ((p.run (asRequest z)).1,(preface z).2)
  dsimp only [Code.run]
  rw [(out z).1]
  refine ⟨f.1,?_⟩
  have v := (out z).2
  have w := f.2
  have d := Nat.le_mul_of_pos_right D (show 0 < (small z).1+1 by omega)
  rw [Nat.add_mul C]
  dsimp only [preface] at *
  omega

end NR53.Reserve.Bundle
