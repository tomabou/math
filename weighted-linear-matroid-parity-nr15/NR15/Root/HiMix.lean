import NR15.Root.HiCourier
import NR53.TieLabGaugeTrim
import NR53.TieLabRecovery

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.High
open NR53 Finset
open scoped Classical

namespace Logbook
open NR53 NR53.Front NR53.Phys NR53.Phys.Reader NR53.Phys.Reader.Collect NR53.Branched
open NR53.Branched.Refill NR53.Branched.Restart NR53.Wedge NR53.Repair.Actual Old NR15.Canopy
open NR53.Wedge.Spin NR15.Vote
open scoped Classical symmDiff
variable {F : Type} [Field F] [DecidableEq F] {n m d o b r p h : ℕ}
  {A : Mat F r p} {w : Fin p → ℤ} {J K : Selection p}
  {S T : Selection r} {L : Prices r h}
  {τ : Reprice.Task (Ordinary.Name p S) n}
  {i j k : Fin n} {x : Tableau F}
  {t : Replace.Packet F} {π s q : Fin n → ℤ}
  {P₀ : FamilyOut F (Fin n)}
  {A₀ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {α : Spin.Structure (Fin n)}
  {l u : Ordinary.Answer} {v : Addr}
  {z : Depot F} {d₀ : Packing.IndexStack F} {a : Layout p S n}
  {c : Mem F} {e : Fin m ↪ Fin n}
  {y : Refill.File F} {pack : Package F}

open NR53.Wedge.Spin.Fold
variable {f g : Replace.Packet F} {θ : Bool}

open NR15.Cedar
variable {o₀ : ℕ} {X : Tableau F} {I : Set ℕ}

open NR15.Laurel
variable {R : Request F} {ν : Reprice.Task (Ordinary.Name p S) m}

local notation "depthZ" => Prod.snd (Prod.fst (Prod.fst (Prod.fst (Prod.fst z))))
local notation "identity" => Function.Embedding.refl (Fin n)

open NR53.Phase
variable {B : Matrix (Fin n) (Fin n) F}

variable [NeZero n]

open NR53.Skew NR53.Skew.Hubs Matrix
open NR53.Repair.Actual.Middle NR53.Repair.Actual.Forest
variable {D C G : Matrix (Fin n) (Fin n) F} {M N : (Fin n → F) →ₗ[F] (Fin n → F)}
  {K₀ : Grid F} {root : Fin n → Fin n}

variable {H : Form F (Fin n → F)} {b₀ : ℕ}

variable {mp : Courier.Mix F} {xs : List (Slip F (Fin n))} {μ : Fin n → Fin n}

def bitsAt (n : ℕ) (g : Replace.Packet F) (x : Tableau F) : Courier.Mix F :=
  (Gauge.trim n g x.2).2.1

def binary (a : Layout p S n) (v : Courier.Mix F) :=
  Gauge.byPair a.peer (fun i => (v i.val).2)

theorem untouched (y : Partners μ xs)
    (e : ∀ l ∈ xs, i ∉ Slip.domain l) : totalMix μ xs i = (1,0) := by
  induction xs with
  | nil => rfl
  | cons x xs h =>
    change mix μ x (totalMix μ xs) i = _
    rw [mix,ite_eq_right (fun w => e x (List.mem_cons_self ..) (by
      rw [(y x (List.mem_cons_self ..)).1,w]
      simp))]
    exact h (fun a k => y a (List.mem_cons_of_mem x k)) (fun a k => e a (List.mem_cons_of_mem x k))

theorem away (r : Read (orderTag n g) 0 xs) (e : g.1 = xs.length)
    (m : ∀ l < g.1, i ∈ Old.area n g l → ¬ Tiny (Old.area n g l)) (y : Partners μ (twos (Fold.fold xs))) :
    totalMix μ (twos (Fold.fold xs)) i = (1,0) := by
  apply untouched y
  intro u t q
  obtain ⟨a,b⟩ := List.mem_filter.mp t
  have o := (domains xs).1.subset (List.mem_map_of_mem (f:=Slip.domain) a)
  obtain ⟨k,h,w⟩ := (names_read r).lists o
  rw [List.length_map,← e] at h
  apply m _ h (w.symm ▸ q)
  rw [w]
  exact of_decide_eq_true b

structure Peels (a : Layout p S n) (x : Tableau F) (g : Replace.Packet F) (mp : Courier.Mix F)
    (G : Matrix (Fin n) (Fin n) F) : Prop where
  unit : IsUnit G
  valid : G = binary a mp
  good : ∀ i : Fin n, (mp i.val).2.2 = 0 ∨ (mp i.val).1 = (a.peer i).val
  still : ∀ i : Fin n, (∀ l < g.1, i ∈ Old.area n g l → ¬ Tiny (Old.area n g l)) → G i = axis F i
  raw : readable n (Reduce.Peel.clean n x g).1 = Repair.transport G (readable n x)

set_option maxHeartbeats 1200000 in
theorem peels (b₀ : Archived a α q x θ g) (h : Holds A w L J S a d v l x)
    (tw : Twin a (shades n x)) : Peels a x g (bitsAt n g x) (binary a (bitsAt n g x)) := by
  obtain ⟨P₀,A₀,H₀,c,_,_,r⟩ := b₀.stored
  obtain ⟨xs,b,_,u,β,Q₀,k,z,_⟩ := Spin.Fold.forest c (sign_odd _)
  obtain ⟨γ,B,E,_,y,p₀,r₀⟩ := k.strip (sign_odd _)
  have a₀ : Aligned a β := ⟨z.zone.trans b₀.sites.zone,fun V => z.edge (b₀.sites.closed V)⟩
  have e := b₀.length.trans b.symm
  have j := Reduce.stack u e
  have t := Layout.peers k a₀
  have v₀ := Reduce.Peel.gather (π:=fun i => x.2 i.val) j t (p₀:=x.2) (fun _ => rfl)
  have b' := (h.peeled tw a₀ k y p₀ r₀ r v₀).2
  have m : binary a (bitsAt n g x) = Gauge.byPair a.peer (totalMix a.peer (twos (Fold.fold xs))) := by
    rw [binary, show (fun i : Fin n => (bitsAt n g x i.val).2) = _ from funext fun i => (v₀.2.1 i).1]
  refine ⟨?_,rfl,fun i => (v₀.2.1 i).2,?_,?_⟩
  · rw [m]
    have s := (Gauge.inverse p₀ t).2.2
    exact ⟨⟨_,_,mul_eq_one_comm.mp s,s⟩,rfl⟩
  · intro i e₁
    ext k
    simp [m,Gauge.byPair,away u e e₁ t]
  · rw [m,← r,r₀]
    exact b'.symm.trans (Gauge.raw_cut p₀ t (B.trans (pairing H₀))).symm

end Logbook
end NR15.Root.High
