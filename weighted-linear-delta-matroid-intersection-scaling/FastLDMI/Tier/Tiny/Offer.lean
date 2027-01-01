import FastLDMI.Tier.Tiny.Commit

/-! # Postprocessing a successful patch with an explicit scalar cost -/

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Tier.Tiny
open Polar Arbor Sectional Trail
noncomputable section
variable {V U W K : Type} [DecidableEq V] [Fintype V] [Field K]
    [DecidableEq W] [Fintype W] [DecidableEq U] [Fintype U]
    {P Q : Book V K} {Y Z : Bin V K} {L M N : Polar.Change V K}
    {X A B : Matrix V V K} {x y : Store V K} {c d : V → Prop} {h i j : V}
    {q p : V → ℤ} {e : U → V} {C D J : Finset V}
    {m n a b : ℕ}

variable {δ : ℤ} {w w' : Work V K} {R : Matrix V V K} {l : List V}
    {E : Matrix (V ⊕ V) V K} {g : V → V} {S : Finset V}


open Pulse Isle

def costWrite (n a : ℕ) := 200*(n+1)*(a+1)

private theorem arithmetic {a b n : ℕ} (x : a ≤ n) (y : b ≤ n) :
    2+(40+a*76+a*(a*23)+1+(2+(3+a*(4+b*14+16)+1+(6+b*(11+a*23))+1+
      (2+(6+b*(11+a*23)+1+1))))) ≤ costWrite n a := by
  unfold costWrite
  have c := Nat.mul_le_mul_left a x
  have d := Nat.mul_le_mul_left a y
  linarith [Nat.zero_le (a*n)]

theorem applyTo_time (r : Axis V) (l : List V) (w : Work V K)
    (y : Store V K) (E : Matrix (V ⊕ V) V K) (v : r.len ≤ n) (z : l.length ≤ n) :
    (applyTo r l w y E).time ≤ costWrite n l.length := by
  refine le_trans ?_ (arithmetic z v)
  simp only [applyTo,bind_time,ref_time,ref_val]
  have a := copy_time l w.output y
  have b := bothWrite_le r l w.links E
  have d := overwrite_le r l w.extra (p:=fun i j => Pulse.cell E (inr i) j)
    (n:=7) (fun _ _ => le_rfl)
  rw [show 7+16=23 from rfl] at d
  omega

def Stable (m : ℕ) (δ : ℤ) (Q : Book V K) (Y : Bin V K) (x : Store V K)
    (L : Polar.Change V K) (J : Finset V) (X B : Matrix V V K)
    (S : Finset V) (w : Work V K) := ∃ M A, Running m δ Q Y x L J X B S w M A

def offer (r : Axis V) (C : Finset V) (w : Work V K)
    (o : Store V K × Matrix (V ⊕ V) V K) := do
  let l ← collect r C
  let y ← Pulse.fst o
  let E ← Pulse.snd o
  applyTo r l w y E

theorem offer_time (r : Axis V) (C : Finset V) (w : Work V K)
    (o : Store V K × Matrix (V ⊕ V) V K) (v : r.len ≤ n) :
    (offer r C w o).time ≤ 10+n*27+costWrite n C.card := by
  have t := (collect_card r C).2.2
  have e : C.card ≤ n := card_le_univ C |>.trans (r.length_eq.symm.le.trans v)
  have a := applyTo_time r _ w o.1 o.2 v (t.le.trans e)
  rw [t] at a
  simp only [offer,bind_time,bind_val,Pulse.fst,Pulse.snd]
  have u := collect_le r C; omega

theorem offer_ok (r : Axis V) (p : h ∉ S) (z : Roots m δ P Q Y x L D J)
    (t : (J ∩ area x.m h).Nonempty) (alt : Alt X) (sep : Between x.m X)
    (s : Running m δ Q Y x L J X B S w M A)
    {o : Store V K × Matrix (V ⊕ V) V K}
    (u : Fixed m Q Y (area x.m h) x L (inputs w.links w.extra) o) :
    Stable m δ Q Y x L J X B (insert h S) (offer r (area x.m h) w o).val := by
  obtain ⟨N,j,g⟩ := u.sound
  obtain ⟨R,k,b⟩ := localized g
  have v : Slice m δ Q Y (partOf x.m h) x o.1 L N R := by
    refine Slice.active j u.normal (u.clear _) ?_ k
    rw [z.increase.same]
    exact (z.affected h t).1.ordinary z.increase (z.inside t)
  have a : Alt w.links := by rw [s.links]; exact Table.inBasis_alt alt _
  have d : Between x.m w.links := by rw [s.links]; exact between_basis s.basis sep
  obtain ⟨l,y,_⟩ := collect_card r (area x.m h)
  have e := applyTo_ok r l (h:=h) y s.internal a d b k.fixed k.unit o.1
  exact ⟨_,_,s.commit p v k.fixed k.unit e⟩

end
end FastLDMI.Tier.Tiny
