import NR53.ReserveChoiceStep

/-! The choice of branch is determined by the work stack and the membership table. The controller never reads the rank used to prove termination. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Reserve
open Finset
variable {F X : Type} [Field F] [DecidableEq F] {I : Type*} {T : I → ℝ}
  {n m k i j s t l : ℕ}
open Front

section
variable {d : Ids} {f : ℕ → ℕ}
open Matrix Skew Skew.Hubs Skew.Hubs.Delayed Classical
variable {U H : Type} [Fintype H] [Fintype U] {D : Family F (Fin n) U} {R : Hubs D H}
  {E : R.Resolution} {M : Table F H (Fin n)}
  {L : Posted F (Fin n)} {σ : Fin n → ℕ}
  {p : Pane F} {q : Index} {u : Stick F} {z y : Fin n → F} {a b : Fin n}
variable {g₀ g₁ : H} {o : Log F} {d₀ : I → ℝ}
variable {r₀ r₁ : Dir} {x₀ : Data F} {h₀ : Header} {f₀ : ℕ → Prop}
variable {v w v₀ v₁ : Desk F H (Fin n)} {A B : Set (Fin n)} {P : Fin n → Prop}
variable {z₀ z₁ : Office F}
variable {d₁ d₂ d₃ : Ids} {N O : Table F H (Fin n)} {D₀ : Fin n → Prop}
variable {X₀ : Data F} {G : Posted F (Fin n)} {A₀ A₁ : Set (Fin n)}
  {Y₀ Y₁ : Mem Bool}
variable {B₀ : Bins} {a₀ a₁ a₂ : Agenda}
variable {c₀ : Reserve.Config F} {s₁ s₂ : Station F} {r₀ : ℕ}
variable {w₀ w₁ w₂ : Queue F} {p₀ : Policy F}

theorem Choose.reject (e : Choose p₀ w₀ w₁ t) (h : permit w₀ p₀ ≠ true) :
    (w₀.1,rest w₀ p₀) = w₁ := by
  cases e with
  | discard => rfl
  | send => contradiction

theorem Choose.accept (e : Choose p₀ w₀ w₁ t) (h : permit w₀ p₀ = true) :
    ∃ l, Replied p₀.1 w₀.1 (target w₀) (rest w₀ p₀).1 w₁.1 w₁.2.1 l ∧
      w₁.2.2 = (rest w₀ p₀).2 ∧ receipt p₀.1 w₁.1 (target w₀) l ≤ t := by
  cases e with
  | discard v => exact Bool.noConfusion (h.symm.trans v)
  | send _ r => exact ⟨_,r,rfl,Nat.le_add_left ..⟩

def Allows (A : Set (Fin n)) (q : Mem Bool) :=
  ∀ i : Fin n, q i.val = true ↔ i ∈ A

def openSet (A : Set (Fin n)) (L : Posted F (Fin n)) := {i | i ∈ A ∧ ¬L.used i}

theorem permit_iff (m : Implements R w₀.1.1 p₀.1.2.2.2 v) (u : Allows A p₀.2.2) :
    permit w₀ p₀ = true ↔ ∃ i : Fin n, target w₀ = i.val ∧
      i ∈ A ∧ R.permits v.M i ∧ ¬v.L.used i := by
  simp only [permit,Bool.and_eq_true,decide_eq_true_eq,axisCount,m.writes.data.length]
  constructor
  · rintro ⟨⟨h,b⟩,c⟩
    let i : Fin n := ⟨target w₀,h⟩
    exact ⟨i,rfl,(u i).mp b,(m.candidate_iff i).mp c⟩
  · rintro ⟨i,e,b,c⟩
    rw [e,u,m.candidate_iff];exact ⟨⟨i.isLt,b⟩,c⟩

end

/-! Add a registration if required, replay with notifications and keep the new index. The old velocity is read once per physical name test. -/
section
variable {f₁ : ℕ → ℕ}
variable {x : I → X} {p₁ : X → Pane F} {q₁ : X → Index} {y₁ : X → Stick F}
  {k₁ i₁ j₁ : X → ℕ} {a₁ : X → Reply}
variable {o₁ : X → Log F} {x₁ : X → Data F} {d₁ : X → Ids}
  {r₁ : X → Dir} {v₁ : X → Union.Links} {w₁ : X → Header}
variable {B : I → Data F} {R : I → Dir} {K J N P : I → ℕ} {D : I → Ids}
  {Y : I → Stick F} {O : I → Log F} {Q : I → Index}
variable {Z : I → Office F} {z₁ : X → Office F} {A : I → Reply}
variable {D' D'' : I → Ids} {S₁ S₂ : I → Station F} {Y₀ : I → Climber F}
variable {E₀ : I → Agenda} {U : I → Bins} {u₁ : X → Bins} {e₁ : X → Agenda}
  {b₁ : X → Mem Bool} {C : I → Config F} {L : I → ℕ}

theorem paid_reply (r : ∀ i, Replied (C i) (S₁ i) (N i) (D i) (S₂ i) (D' i) (L i))
    (c : Paid F x C T) (s : Paid F x S₁ T) (a : Paid F x N T) (l : Paid F x D T)
    (h : ∀ i, 1 ≤ (C i).2.2.2)
    (b : ∀ i, (receipt (C i) (S₂ i) (N i) (L i):ℝ) ≤ T i) :
    Paid F x (fun i => (S₂ i,D' i)) T := by
  have g : Budget T := fun i => le_trans (by exact_mod_cast receipt_pos ..) (b i)
  have w := Fixed.var (F:=F) (X:=Config F × Index × ℕ)
  have p : Paid F x (fun i => (S₂ i).2) T := by
    apply ((c.pair (s.snd.pair a)).seq
      (paid_admit w.fst w.snd.fst w.snd.snd g (fun i =>
        le_trans (Nat.cast_le.mpr (Nat.le_add_right _ _)) (b i)))).congr
    exact fun i => (r i).1.symm
  apply (p.pair (s.fst.pair (c.snd.snd.snd.pair (a.pair l)))).seq
  have v := Paid.input (F:=F) (T:=T)
    (a:=fun i => ((S₂ i).2,(S₁ i).1,(C i).2.2.2,N i,D i))
  have t := paid_broadcast (fun i => (r i).2) v.snd.fst v.fst v.snd.snd.fst
    v.snd.snd.snd.fst v.snd.snd.snd.snd h (fun i =>
      le_trans (Nat.cast_le.mpr (Nat.le_add_left _ _)) (b i))
  exact (t.pair v.fst).thenFixed ((Fixed.left.fst.pair Fixed.right).pair Fixed.left.snd) g

/-! Only a valid eligible candidate invokes the numerical transaction. The expanded list is passed by handle to the chosen branch. -/
section
variable {W W' : I → Queue F} {P : I → Policy F} {w₂ : X → Queue F}
  {p₂ : X → Policy F} {h₁ : X → Header}

theorem paid_rest (p : Paid F x P T) (w : Paid F x W T)
    (h : Budget T) (b : ∀ i, (popFee (W i) (P i):ℝ) ≤ T i) :
    Paid F x (fun i => rest (W i) (P i)) T := by
  apply paid_expand p.snd.fst w.fst.fst p.fst.snd.snd.snd w.snd h
  · exact fun i => le_trans (Nat.cast_le.mpr ((Nat.le_succ _).trans
      (Nat.le_mul_of_pos_left _ (Nat.succ_pos _)))) (b i)
  · exact fun i => le_trans (Nat.cast_le.mpr ((Nat.le_succ _).trans
      (Nat.le_mul_of_pos_right _ (Nat.succ_pos _)))) (b i)

theorem paid_choice (r : ∀ i, Choose (P i) (W i) (W' i) (L i))
    (p : Paid F x P T) (w : Paid F x W T)
    (h : ∀ i, 1 ≤ (P i).1.2.2.2) (b : ∀ i, (L i:ℝ) ≤ T i) :
    Paid F x W' T := by
  have g : Budget T := fun i => le_trans (by exact_mod_cast (r i).positive) (b i)
  have l i := le_trans (Nat.cast_le.mpr (r i).lower) (b i)
  have d := paid_rest p w g l
  apply Paid.split g (paid_permit p w l)
  · let J := {i // permit (W i) (P i) = true}
    choose t y z e using fun i : J => (r i).accept i.property
    have u : Budget (fun i : J => T i) := fun i => g i
    have a := w.thenFixed (fixed_target Fixed.var) g
    apply ((d.pair (p.fst.pair (w.fst.pair a))).pull (fun i : J => i.val)).seq
    have f := Paid.input (F:=F) (T:=fun i : J => T i)
      (a:=fun i : J => (rest (W i) (P i),(P i).1,(W i).1,target (W i)))
    have q := paid_reply y f.snd.fst f.snd.snd.fst f.snd.snd.snd f.fst.fst (fun i => h i)
      (fun i => (Nat.cast_le.mpr (e i)).trans (b i))
    apply ((q.pair f.fst.snd).thenFixed
      (Fixed.left.fst.pair (Fixed.left.snd.pair Fixed.right)) u).congr
    intro i
    exact Prod.ext rfl (Prod.ext rfl (z i).symm)
  · exact ((w.fst.pair d).pull Subtype.val).congr fun i => (r i.val).reject i.property

end

end

/-! Potential for the work stack and unscanned buckets. Credits for actual releases may be spent by later stale pops. -/
section
variable {d : Ids} {f : ℕ → ℕ}
open Matrix Skew Skew.Hubs Skew.Hubs.Delayed Classical
variable {U H : Type} [Fintype H] [Fintype U] {D : Family F (Fin n) U} {R : Hubs D H}
  {E : R.Resolution} {M : Table F H (Fin n)}
  {L : Posted F (Fin n)} {σ : Fin n → ℕ}
  {p : Pane F} {q : Index} {u : Stick F} {z y : Fin n → F} {a b : Fin n}
variable {g₀ g₁ : H} {o : Log F} {d₀ : I → ℝ}
variable {r₀ r₁ : Dir} {x₀ : Data F} {h₀ : Header} {f₀ : ℕ → Prop}
variable {v w v₀ v₁ : Desk F H (Fin n)} {A B : Set (Fin n)} {P : Fin n → Prop}
variable {z₀ z₁ : Office F}
variable {d₁ d₂ d₃ : Ids} {N O : Table F H (Fin n)} {D₀ : Fin n → Prop}
variable {X₀ : Data F} {G : Posted F (Fin n)} {A₀ A₁ : Set (Fin n)}
  {Y₀ Y₁ : Mem Bool}
variable {B₀ : Bins} {a₀ a₁ a₂ : Agenda}
variable {c₀ : Reserve.Config F} {s₁ s₂ : Station F} {r₀ : ℕ}
variable {w₀ w₁ w₂ : Queue F} {p₀ : Policy F}

def reserveTime (p : Policy F) (w : Queue F) :=
  backlog p.2.1 p.1.2.2.1 w.2 * (p.1.2.2.2+1)
def overhead (k : ℕ) := 4*(k+1)+1

theorem reserve_step (m : Implements R w₀.1.1 p₀.1.2.2.2 v)
    (h : 0 < w₀.2.1.1) (s : p₀.1.2.2.1 = n) :
    popFee w₀ p₀ + reserveTime p₀ (w₀.1,rest w₀ p₀) = reserveTime p₀ w₀ := by
  simp only [reserveTime,rest,popFee,s]
  rw [Nat.add_comm,← add_mul,backlog_step m h]

theorem reserve_reply (m : Implements R w₀.1.1 p₀.1.2.2.2 v)
    (h : 0 < w₀.2.1.1) (s : p₀.1.2.2.1 = n)
    (e : Replied p₀.1 w₀.1 (target w₀) (rest w₀ p₀).1 s₂ d₂ t) :
    popFee w₀ p₀ + receipt p₀.1 s₂ (target w₀) t +
      reserveTime p₀ (s₂,d₂,(rest w₀ p₀).2) ≤
    reserveTime p₀ w₀ + overhead p₀.1.2.2.2 * receipt p₀.1 s₂ (target w₀) t := by
  rw [← reserve_step m h s]
  unfold reserveTime backlog overhead
  dsimp only
  have u := Nat.mul_le_mul_right (p₀.1.2.2.2+1) e.size
  linarith

end

end NR53.Reserve
