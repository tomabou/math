import FastLDMI.Small.Code.Level

open Matrix Finset
open LDMI hiding depth
open scoped Matrix
namespace FastLDMI.Small.Code
open Arbor Polar Motion Isle Pulse
noncomputable section
variable {V K U : Type} [Fintype V] [DecidableEq V] [Field K] [Fintype U] [DecidableEq U]
  {C : Finset V} {P Q : Input V K} {h i j : V} {e : U → V}
  {L M N : Matrix V V K} {q : V → ℤ} {f : V → K} {l p : ℤ}
  {x y : Store V K} {d : Decision V K} {u : ℤ} {m : V → V}
variable {W : Type} [Fintype W] [DecidableEq W] {B A n r fee : ℕ} {D : Finset V}
variable {S : V → Answer V K} {Z : V → Matrix V V K}
variable {b : Bed V K} {v : Axis V}


variable [DecidableEq K] {t : Twig V K} {a : Worker V K}

def hit (v : Axis V) (m : V → V) (g g' : V → ℤ) (a : Worker V K)
    (C : Finset V) (h : V) (q : V → ℤ) (t : Twig V K) :=
  Grove.Code.inspectTwig t (fun _ => idle v C h q t)
    (fun _ _ => pair v C h q g g' t)
    fun l f b c => do
      let z ← ref (Store.mk b c)
      level v C h m l f z a

theorem tag_time (t : Twig V K) {I : Type} (a : Unit → Pulse I)
    (b : Matrix V V K → Matrix V V K → Pulse I)
    (c : ℤ → (V → K) → Bed V K → (V → Twig V K) → Pulse I) :
    (Grove.Code.inspectTwig t a b c).time = match t with
    | .point => 10+(3+(a ()).time)
    | .pair R J => 10+(3+(3+(b R J).time))
    | .fork l f x y => 10+(3+(3+(c l f x y).time)) := by cases t <;> rfl

theorem hit_fork (v : Axis V) (m : V → V) (g g' : V → ℤ) (a : Worker V K)
    (C : Finset V) (h : V) (q : V → ℤ) (l : ℤ) (f : V → K) (b : Bed V K) (c : V → Twig V K) :
    let w := hit v m g g' a C h q (.fork l f b c)
    let y := level v C h m l f ⟨b,c⟩ a
    w.val = y.val ∧ w.time ≤ 20+y.time := by
  simp only [hit,Grove.Code.twig_val,tag_time,bind_time,bind_val,ref_val,ref_time,true_and]
  omega

theorem hit_pair (v : Axis V) (m : V → V) (g g' : V → ℤ) (a : Worker V K)
    (C : Finset V) (h : V) (q : V → ℤ) (L M : Matrix V V K) :
    let w := hit v m g g' a C h q (.pair L M)
    w.val = rest C h (raised q g g') (.pair L M) ∧ w.time ≤ 16+300*extent v C := by
  simp only [hit,Grove.Code.twig_val,tag_time,pair_val,true_and]
  have := pair_le v C h q g g' (.pair L M)
  omega

def Trusted (v : Axis V) (r B : ℕ) (P Q : Input V K) (D : Finset V) (k : ℕ)
    (a : Worker V K) :=
  ∀ {C h q L t}, Scope r B P Q C D h q L t → C.card ≤ k →
    (a C h q t).Ensures (Correct r B P Q C D h q L t) (bill v C B)

theorem hit_ok (s : Scope r B P Q C D h q L t) (u : ∃ i ∈ C, i ∈ D)
    (k : C.card ≤ n+1) (ih : Trusted v r B P Q D n a) :
    let w := hit v P.mate P.pay Q.pay a C h q t
    Correct r B P Q C D h q L t w.val ∧ w.time + 35*(v.len+1) ≤ bill v C B := by
  have z := s.valid
  cases z with
  | point y => exact (s.ordinary _ s.root y.fixed).elim
  | @pair _ _ _ _ R J y =>
    obtain ⟨b,c⟩ := hit_pair v P.mate P.pay Q.pay a C h q R J
    have d := base_bill v s.root B
    refine ⟨?_,?_⟩
    · rw [b]; exact ⟨L,s.pair y,.leaf y⟩
    unfold extent at *; omega
  | @fork _ _ _ _ l f b M c y p =>
    have j (i) (g : i ∈ sons C b.m) := ih (s.kid y p g)
      (show (part C b.m i).card ≤ n from by have := decrease y i; omega)
    have t := level_ok (x:=⟨b,c⟩) v s y p u a j
    obtain ⟨e,d⟩ := hit_fork v P.mate P.pay Q.pay a C h q l f b c
    exact ⟨by rw [e]; exact t.1,by have := t.2; omega⟩


end
end FastLDMI.Small.Code
