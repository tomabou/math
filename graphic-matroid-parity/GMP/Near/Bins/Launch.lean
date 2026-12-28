import GMP.Near.Bins.Assemble

/-!
# Preparing one numerical state and funding both cursor layers
-/

namespace GMP.Near.Bins

open GMP.Cost GMP.Queries.Digit GMP.Reduction.ArrayCode

variable {E : Type} {x : Epoch}

theorem effort_slots (x : Epoch) (L P : ℕ) : slots x+1 ≤ effort x L P := by
  unfold effort fuel
  omega

theorem effort_headers (x : Epoch) (L P : ℕ) : L*heads x+1 ≤ effort x L P := by
  unfold effort
  omega

theorem effort_links (x : Epoch) (L P : ℕ) : L*slots x ≤ effort x L P := by
  have := Nat.le_mul_of_pos_right (L*slots x) (show 0 < P+1 from Nat.succ_pos P)
  unfold effort
  omega

theorem issue_bound (R : Rule x) (B P : ℕ) :
    issueCost R B+1 ≤ (24+2*B)*effort x R.copies P := by
  have := effort_slots x R.copies P
  have := effort_headers x R.copies P
  have := Nat.mul_le_mul_left (2*B) (effort_links x R.copies P)
  rw [issueCost,capacity,Nat.add_mul]
  omega

theorem launch_spec (g : Gate E) (A B : ℕ) :
    ∃ K, ∀ s S c (m : Memory E) (R : Rule (home m,c)) P,
      Primed s S c m → Correct (home m,c) → Testing R S g P →
      let z := launch g ((c,R.copies),m)
      Present R S A B z.1 ∧ z.1.1.2.1.2 = m.1.2 ∧
      z.2+backendBank S A B z.1 ≤ memoryBank S A m+K*effort (home m,c) R.copies P := by
  obtain ⟨K,work⟩ := schedule_spec g
  refine ⟨K+(24+2*B),?_⟩
  intro s S c m R P h ok test
  obtain ⟨done,cost⟩ := work _ R S P _ ok test h.valid
  obtain ⟨out,eq,pay⟩ := assemble_spec h A B ok done
  have := issue_bound R B P
  refine ⟨out,eq,?_⟩
  simp only [launch,Cost.bind,lineUp,Nat.add_mul K] at pay ⊢
  omega

abbrev Active (E : Type) := Graph × Union.Local (Backend E)
abbrev Input (E : Type) := (Graph × ℕ) × Cuts × Memory E

def activate (g : Gate E) (v : Input E) : Run (Active E) :=
  Cost.bind (Union.install v.1) fun a =>
  let z := launch g ((v.2.1,v.1.2),v.2.2)
  ((v.1.1,z.1,a),z.2)

theorem checkedActivate (g : Gate E) : Checked Bit (activate g) := by
  have pre : Move Bit (fun v : (Cuts × Memory E) × (Graph × ℕ) × Union.Cache =>
      ((v.2.1.1,v.2.2),(v.1.1,v.2.1.2),v.1.2)) := by certify_cost
  have post : Move Bit (fun v : (Graph × Union.Cache) × Backend E =>
      (v.1.1,v.2,v.1.2)) := by certify_cost
  exact .pipe (.input .swap (.frame Union.checkedInstall))
    (.output (.input pre (.frame (checkedLaunch g))) post)

def balance (S : Snapshot E) (A B C : ℕ) (v : Active E) :=
  backendBank S A B v.2.1 + C*(3*Union.credit v.2.2)

def Online (N : Network) (R : Rule x) (S : Snapshot E) (A B : ℕ) (v : Active E) :=
  v.1 = N.g ∧ ∃ d r f, Compiled R d r f ∧
    Union.ReadyAt (scene N R S d r f A B) v.2

def payload (v : Active E) := v.2.1.1.2.1.2

end GMP.Near.Bins
