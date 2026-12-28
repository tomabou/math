import GMP.Near.Short.Roster

/-!
# Constant cost per scalar threshold after linear preparation
-/

namespace GMP.Near.Short

open GMP.Cost GMP.Queries.Digit GMP.Near.Fixed GMP.Near.Micro

abbrev Search := Kit × Array Codes
abbrev Locator := Library × ℕ × ℕ
abbrev Question := Search × ℕ × ℕ × ℕ

def fetch (w : Question) :=
  let u := w.2.1
  let p := Bins.axis (w.1.2[u]?.getD Short.none) w.2.2.1
  (p.1,p.2,extent w.1.1.2 u,w.2.2.2)

def readKey (z : Locator) := key z.1 z.2.1 z.2.2

def answer (k : ℕ) (w : Question) :=
  Pred.safe k readKey ((w.1.1.1,fetch w),w.1.1.2,w.2.1,w.2.2.1)

def fetchFormula : Formula Bit fetch := by fixed_formula
def readKeyFormula : Formula Bit (fun z : Locator × ℕ => readKey z.1 z.2) := by fixed_formula

def answerFormula (k : ℕ) : Formula Bit (answer k) :=
  fetchFormula.save (Formula.focus (h := fun z : Question × Pred.Args =>
    ((z.1.1.1.1,z.2),z.1.1.1.2,z.1.2.1,z.1.2.2.1)) (by certify_cost)
    (Pred.safeFormula k readKeyFormula))

theorem roster_spec (k : ℕ) : ∃ C, ∀ s A c y z L, Charted y z L A →
    Pred.Valid s A c → y.2.1 ≤ 2^(s*k) →
    let out := roster k (c,L)
    Ready s k A L out.1 ∧ out.2 ≤ C*(L.1.size+L.2.1.size+1) := by
  obtain ⟨H,b⟩ := (allScan k).bound
  obtain ⟨P,p⟩ := weighted_spec Short.none ownerFormula (prepareOne k)
  refine ⟨P+7+H,?_⟩
  intro s A c y z L h data fit
  let f := Bins.first z.1.2
  have mono (u) (hu : u < L.1.size) : f u ≤ f (u+1) :=
    h.stock.ready.le (hu.trans_eq h.size)
  have price (u) (hu : u < L.1.size) :
      CodesFit s k A L u (prepareOne k ((c,L),u)).1 ∧
        (prepareOne k ((c,L),u)).2 ≤ H*(f (u+1)-f u+1) := by
    rw [prepareOne,(allScan k).value]
    exact ⟨codes_fit h data fit hu,(b (c,L,u)).trans
      (Nat.mul_le_mul_left _ (Nat.add_le_add_right (h.span u hu) _))⟩
  obtain ⟨out,time⟩ := p (c,L) _ f H mono price
  have total : f L.1.size = L.2.1.size := by
    rw [h.size,h.len]
    exact h.stock.ready.top
  dsimp only at time
  rw [total] at time
  refine ⟨out,time.trans ?_⟩
  simp only [Nat.add_mul,Nat.mul_add,Nat.mul_one]
  omega

variable {s k A u t : ℕ} {c : Pred.Catalog} {L : Library} {r : Array Codes}

theorem Ready.seek (ok : Ready s k A L r) (data : Pred.Valid s A c) (hu : u < L.1.size)
    (ht : t < 4) (d : ℕ) :
    Boundary (extent L u) (key L u t) d (answer k (((c,L),r),u,t,d)) := by
  obtain ⟨p,eq,all⟩ := ok.cell u hu
  simp only [answer,fetch,eq,Option.getD_some]
  exact Pred.Prepared.safe (v := readKey) (x := (L,u,t)) (all _ ht) data

end GMP.Near.Short
