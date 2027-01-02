import NR15.Root.HiSignal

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


theorem fixed_raw (d₁ : Source A w L J S l u z x v τ B s α) (c₀ : Masks u J S)
    (e₀ : Tight A w L J S J S) (h : Holds A w L J S (layout τ) z.1.1.1.1.2 v l x) :
    let a := office r p z v l u x
    let m := bitsAt n (initialArchive z) x
    let G := binary (layout τ) m
    Peels (layout τ) x (initialArchive z) m G ∧
    readable n a.1.table = cut a.2.2 (Repair.transport G (readable n x)) := by
  have v₀ : Twin (layout τ) (shades n x) := d₁.sync.axes.symm ▸ d₁.sync.pair
  have q : Peels (layout τ) x (initialArchive z) (bitsAt n (initialArchive z) x)
      (binary (layout τ) (bitsAt n (initialArchive z) x)) := by
    rcases d₁.arc with b|b <;> exact peels b h v₀
  refine ⟨q,?_⟩
  have e := d₁.filed.length
  have a := office_eq (x:=x) (v:=v) (l:=l) (u:=u) (r:=r) (p:=p) e
  rw [a.2.1,office_pass e,← q.raw,ready,d₁.align.raw]
  have b := (unchanged d₁.reduce.1 c₀ e₀).1
  congr 1
  let y := (Restart.normalized z x).1
  change readable n (Branched.replace (revision n r p v l u y)) = _
  have r₁ : readable n (Branched.replace (revision n r p v l u y)) = readable n y := by
    ext i j
    exact congrArg (fun z => Flip.cell z i.val j.val) b
  rw [r₁]
  dsimp only [y,Restart.normalized]
  rw [e]

structure Received (n r p : ℕ) (v : Addr) (z : Depot F) (x : Tableau F)
    (a : Package F) (m : Courier.Mix F) (G : Matrix (Fin n) (Fin n) F) (E : Set (Fin n)) :
    Prop where
  status : Courier.Status G a.2.2 E z.1.1.1.1.2 m
  still : ∀ i : Fin n, (∀ l < (initialArchive z).1, i ∈ Old.area n (initialArchive z) l →
    ¬ Tiny (Old.area n (initialArchive z) l)) → G i = axis F i
  clear : ∀ i ∈ E, a.2.2 i.val = 0
  raw : readable n a.1.table = cut a.2.2 (Repair.transport G (readable n x))
  labels : ∃ (T : Selection r) (b b' : Layout p T n),
    Names b v ∧ Names b' a.2.1 ∧ b'.leg = b.leg ∧ E = Set.range b.leg

theorem receive (a₀ : Branched.Full A w L J S l (z,x,v) d₀)
    (c₀ : Masks u J S) (e₀ : Tight A w L J S J S) (size : z.1.1.1.1.1 = n) :
    ∃ G E, Received n r p v z x (office r p z v l u x) (bitsAt n (initialArchive z) x) G E := by
  obtain ⟨τ,B,s,α,d₁,h,b,l₁,n₁,m⟩ := respond a₀ c₀ e₀ size
  obtain ⟨q,w⟩ := fixed_raw d₁ c₀ e₀ h
  have e : (office r p z v l u x).2 = _ := office_pass size
  rw [← e] at n₁ m
  refine ⟨_,_,?_,q.still,m,w,⟨S,layout τ,b,h.names,n₁,l₁,rfl⟩⟩
  exact q.status (d₁.sync.axes.symm ▸ d₁.sync.pair) (fun i => Cedar.bits i d₁.filed d₁.sync) m

end Logbook
end NR15.Root.High
