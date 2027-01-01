import FastLDMI.Platter.Write

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Platter
open Global Global.Finder Polar Bundle Arms Arbor Scaling Small
noncomputable section
set_option synthInstance.maxSize 1800
variable {V U K : Type} [Fintype V] [DecidableEq V] [Field K]
    [Fintype U] [DecidableEq U]
    {P : Input V K} {L A B : Matrix V V K} {x : Bed V K} {X : Store V K}
    {m : V → V} {h i j : V} {e : U → V} {k : U}
    {Y : Badge.Info V K} {Z : V → Badge.Info V K} {H D : Finset V}
    {z : V → Spoke.Cell V K} {u : Record U K} {v : Axis V} {a : Axis U}
    {N M R γ b c t n f : ℕ} {ε : ℝ}

open Pulse Spoke
variable {w : V → Writer V}

def procedure {A B : Type} (f : A → Pulse B) : Task A B :=
  fun x y c => y = (f x).val ∧ c = (f x).time

theorem deterministic {A B : Type} (f : A → Pulse B) : (procedure f).Deterministic := by
  rintro _ _ _ _ _ ⟨rfl,rfl⟩ ⟨rfl,rfl⟩
  exact ⟨rfl,rfl⟩

theorem under {A B : Type} {f : A → Pulse B} {x : A} {y : B}
    (p : (f x).Ensures (· = y) n) : (procedure f).Under x y n :=
  ⟨_,⟨p.1.symm,rfl⟩,p.2⟩

def Registers (γ : ℕ) (m : V → V) (Y : Badge.Info V K) (w : V → Writer V) :=
  ∀ h ∈ sons univ m, Marks (part univ m h) h Y.output (amount γ (part univ m h)) (w h)

abbrev Cache (V : Type) := (V → V) × (V → Writer V)

def extract (v : Axis V) (r : Cache V × Finset V) := do
  let j ← fst r
  let m ← fst j
  let w ← snd j
  let d ← snd r
  let a ← tab v ref
  let y ← tab v fun _ => ref false
  let b ← enlistAll v a m w d y
  Pulse.mask v (Pulse.read b)

theorem expense (s : Surface P All x L) (γ : ℕ) :
    Spoke.total γ univ x.m ≤ 100*(γ+1)*(Fintype.card V)^2 := by
  have s' : Surface P (Isle.inside univ) x L := by rwa [all_eq]
  calc
    _ ≤ ∑ i ∈ sons univ x.m, 100*(γ+1)*(part univ x.m i).card*Fintype.card V :=
      sum_le_sum fun i _ => by
        unfold Spoke.amount
        rw [pow_two,← mul_assoc]
        exact Nat.mul_le_mul_left _ (card_le_univ _)
    _ = _ := by rw [← sum_mul,← mul_sum,partition s',card_univ,pow_two,mul_assoc _ _ (Fintype.card V)]

def outlay (v : Axis V) (γ : ℕ) := 200*(γ+1)*(v.len+1)^2

theorem extract_ok (v : Axis V) (d : Showing P x L Y) (s : Surface P All x L)
    (reg : Registers γ x.m Y w) (ok : (d.shelf s).slots.Allowed D) :
    (procedure (extract v)).Under ((x.m,w),D) ((d.shelf s).mask D) (outlay v γ) := by
  have s' : Surface P (Isle.inside univ) x L := by rwa [all_eq]
  have l : Span (Isle.inside (univ : Finset V)) id := by rw [all_eq]; exact Span.all _
  have r : Badge.Frame Y x id (d.shelf s).slots := ⟨fun _ => rfl,d.full s,by rw [d.slots];rfl⟩
  have t := Spoke.selected s' l r ok v reg (fun _ => false)
  apply under
  unfold extract
  simp only [fst,snd,bind_time,bind_val,Ensures,tab_val,ref_val]
  constructor
  · ext j
    rw [mask_val,Axis.mem_bits,d.mask s ok]
    exact (t.1 j).trans (or_iff_right Bool.false_ne_true)
  have b := tab_le v (p:=ref) (n:=1) fun _ => le_rfl
  have q := tab_le v (p:=fun _ => ref false) (n:=1) fun _ => le_rfl
  have r' := mask_le v (p:=Pulse.read (enlistAll v id x.m w D fun _ => false).val)
    (n:=3) (fun _ => le_rfl)
  have t' := t.2
  simp only [show @id V = fun i => i from rfl] at r' t'
  have h := expense s γ
  rw [← v.length_eq] at h
  unfold outlay
  nlinarith only [b,q,t',r',h,Nat.zero_le γ,Nat.zero_le v.len,Nat.zero_le (γ*v.len),Nat.zero_le (v.len^2),
    Nat.zero_le (γ*v.len^2)]

end
end FastLDMI.Platter
