import NR15.Tier.Market
import NR15.Tier.MarketPlant

/-! Local ranks of the original physical axes. Zero denotes a
dummy axis. Positive ranks are shifted by one. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Tier.Market
open NR53 NR53.Phys NR53.Wedge NR53.Wedge.Recover NR53.Branched
open NR53.Front Finset Matrix NR53.Skew NR53.Skew.Hubs
open NR15.Root.Tags NR15.Tier.Deal
open NR15.Tier.Wire.Reader (Image run cabinet)
variable {F : Type} [Field F] [DecidableEq F] {r p h n : ℕ} {A : NR53.Mat F r p} {J : Selection p}
  {S : Selection r} {w : Fin p → ℤ} {L : Prices r h}
  {U H : Type} [Fintype U] {D : Family F (Fin n) U} {R : Hubs D H}
  {P : H → FamilyOut F (Fin n)} {f : Fin n → Prop} {m : Fin n → Fin n}
  {g : ↥S → Fin n} {z : Depot F}
  {τ : Reprice.Task (Ordinary.Name p S) n}
  {C : Matrix (Fin n) (Fin n) F} {s : Fin n → ℤ}


abbrev Count := Mem Ids × Mem ℕ
abbrev Census := Count × Count

def census (p : ℕ) (d : Book F) : Census :=
  (Gather.steps (mark d) d.1 p,Gather.steps (mark d) (fun j => !(d.1 j)) p)

def packets (d : Book F) (c : Census) (k : ℕ) : Hand F :=
  ((c.1.1 k,c.2.1 k),k,d.2)

theorem packets_eq (p : ℕ) (d : Book F) (j : ℕ) :
    packets d (census p d) j = hand p d j := by
  simp only [packets,census,Gather.first,hand,Gather.split]

def rev (d : Book F) (c : Census) (i : ℕ) :=
  if d.1 i then c.1.2 i else (c.1.1 (mark d i)).1 + c.2.2 i

theorem rev_index (d : Book F) (k : ℕ) (i : Fin (pairs (hand p d k))) :
    rev d (census p d) (put p d k i).val = i.val := by
  let v := Gather.valid p (mark d) d.1 k
  have h : d.1 (put p d k i).val = true ↔ i.val < (Gather.collect p (mark d) d.1 k).1 :=
    (v.at_pos i).2.2
  have b : mark d (put p d k i).val = k := v.owner i
  have e : (put p d k i).val = Gather.index (Gather.split p (mark d) d.1 k) i.val := rfl
  rw [rev,b]
  split
  next m =>
    have l := h.mp m
    rw [e,Gather.index,Gather.split,ite_eq_left l]
    exact Gather.lookup _ _ _ _ _ l
  next m =>
    have l := mt h.mpr m
    have a := i.isLt
    change i.val < (Gather.collect p (mark d) d.1 k).1 +
      (Gather.collect p (mark d) (fun j => !(d.1 j)) k).1 at a
    have w := Gather.lookup (mark d) (fun j => !(d.1 j)) p k
      (i.val-(Gather.collect p (mark d) d.1 k).1) (by omega)
    rw [e,Gather.index,Gather.split,ite_eq_right l]
    simp only [census,Gather.first,w]
    omega

def linear (d : Book F) (i : ℕ) :=
  let j := d.2.1.1 (i/2)
  if i%2 = 0 then j else d.2.1.2.1 j

def localAt (d : Book F) (c : Census) (i : ℕ) :=
  2*rev d c (i/2) + i%2 + 1

def reverse (p : ℕ) (d : Book F) :=
  plant 0 (2*p) (fun _ => true) (linear d) (localAt d (census p d))

theorem address (d : Book F) (a : Names (layout τ) d.2.1) (i : Fin p) (b : Bool) :
    linear d (2*i.val + leg b) = ((layout τ).leg (i,b)).val := by
  unfold linear
  dsimp only
  rw [show (2*i.val+leg b)/2 = i.val by unfold leg;split <;> omega,a.other,a.tip]
  cases b <;> simp [leg]

theorem unpack (j : ℕ) (h : j < 2*p) : ∃ i : Fin p, ∃ b, j = 2*i.val + leg b := by
  refine ⟨⟨j/2,by omega⟩,decide (j%2 ≠ 0),?_⟩
  by_cases b : j%2 = 0 <;> simp [leg,b] <;> omega

theorem reverse_link (d : Book F) (a : Names (layout τ) d.2.1) (j : ℕ)
    (i : Axis (hand p d j)) :
    reverse p d (link τ d j i).val = (number (hand p d j) i).val + 1 := by
  let u := put p d j i.1
  let b := i.2
  have q : 2*u.val + leg b < 2*p := by unfold leg;split <;> omega
  unfold reverse
  apply plant_at
  · exact ⟨_,q,rfl,address d a u b⟩
  intro k l _ t
  obtain ⟨v,w,rfl⟩ := unpack k l
  rw [address d a] at t
  have e : (v,w) = (u,b) := (layout τ).pair (Fin.ext t)
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj e.symm
  rw [localAt,show (2*u.val+leg b)/2 = u.val by unfold leg;split <;> omega,
    show (2*u.val+leg b)%2 = leg b by unfold leg;split <;> omega,number_eq]
  exact congrArg (fun z => 2*z+leg b+1) (rev_index d j i.1)

theorem reverse_miss (d : Book F) (a : Names (layout τ) d.2.1) (j : Fin n)
    (m : j ∉ Set.range (layout τ).leg) :
    reverse p d j.val = 0 := by
  apply plant_miss
  intro i l _
  obtain ⟨v,w,rfl⟩ := unpack i l
  rw [address d a]
  exact fun e => m ⟨(v,w),Fin.ext e⟩

end NR15.Tier.Market
