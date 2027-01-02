import NR15.Tier.IoLight
import NR15.Tier.DcStorm
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Repair.Actual.Middle.Veil
open Matrix Finset Skew Skew.Hubs Front Phys Wedge Wedge.Spin
open Phys.Reader Phys.Reader.Collect Spin.Deferred Branched Branched.Rescan.Period
open NR15 NR15.Root NR15.Watch NR15.Flag
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {n : ℕ} [NeZero n]
  {κ κ' : Replace.Packet F} {i j t : Fin n} {b e k o l r d : ℕ}
  {z y : Cabinet F} {χ : Fin n → Bool} {p q π : Fin n → ℤ}
  {α : Spin.Structure (Fin n)} {γ : Upper (Fin n)}
  {P : FamilyOut F (Fin n)} {A₀ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {f : Fin n → Fin n} {X : Set (Fin n)} {μ : Mem Bool}

open Phys.Bands

variable {T : ℕ} {δ r₀ : Fin n → ℕ}

open Spin.Deferred.Nested
variable {J K : Matrix (Fin n) (Fin n) F} {M : (Fin n → F) →ₗ[F] (Fin n → F)}
  {root : Fin n → Fin n}

open Branched.Reduce Branched.Reduce.Peel Branched.Rescan NR53.Repair.Actual.Forest

open NR53.Repair.Actual.Middle.Veil.Release
variable {m : Menu n} {τ : Account n} {φ g : Fin n → Fin n}
  {X₀ H₀ L : Set (Fin n)} {Y : Set (Fin n)} {side : Fin n → Bool}

variable {ν : Fin n → Prop} {χ' : Fin n → Bool}

variable {x : Tableau F}

open NR15.Cedar
variable {P' : FamilyOut F (Fin n)} {B₀ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {π' : Fin n → ℤ} {I : Set ℕ}

open NR15.Radius NR53.Branched.Refill NR53.Branched.Rescan.Renew
open NR15.Small.Screen.Dual.Terminal NR15.Small.Screen.Dual.Forecast.Sprint
variable {h W r₁ p₁ : ℕ} {Λ : Selection r₁} {a₀ : Layout p₁ Λ n} {V : Grid F}
  {C D : Matrix (Fin n) (Fin n) F} {labels mates : Mem ℕ} {inc : Mem ℤ}
  {b₀ : Review.Data F}


open Prefixes
variable {w : Review.Data F} {solver : Sparse.Input F → Sparse.Stage F}
  {β : Spin.Structure (Fin n)} {G D₀ D₁ : Matrix (Fin n) (Fin n) F}
  {B : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)} {O : Form F (Fin n → F)}
  {out : Raise.Done F} {file : Refill.File F} {z' : Cabinet F}

open NR15.Filtered
namespace Pinnacle

open Spin.Deferred.Nested.Cut
variable {N H R R' t₀ b₁ P₀ : ℕ} {η : Replace.Packet F} {G₀ : Fin n → FamilyOut F (Fin n)}
    {pin : Fin n → Fin n}



open Express
variable {c : Upper (Fin n)} {mask : Set (Fin n) → Bool → Prop}

theorem light_amount (a : Charted n η χ' y)
    (r : ∀ k < η.1, i ∈ Old.area n η k → ∃ l, Mount n κ η l k) :
    amount n η χ mask i ≤ amount n κ χ mask i := by
  have q (k : ℕ) (h : k ∈ (range η.1).filter fun k =>
      i ∈ Old.area n η k ∧ mask (Old.area n η k) (χ (Old.pin n η k))) :
      ∃ l, Mount n κ η l k := by
    obtain ⟨g,v,_⟩ := mem_filter.mp h
    exact r _ (mem_range.mp g) v
  choose! g v using q
  unfold Express.amount
  rw [← sum_filter,← sum_filter]
  apply Finset.sum_le_sum_of_injOn g
  · intro k h l e y
    exact (v k h).unique a (y.symm ▸ v l e)
  · apply image_subset_iff.mpr
    intro k h
    have m := v k h
    refine mem_filter.mpr ⟨mem_range.mpr m.old,?_⟩
    rw [m.zone,m.tip]
    exact (mem_filter.mp h).2
  · intro k h
    exact (v k h).time.symm.le
  exact fun _ _ _ => Nat.zero_le _

theorem lit_amount (u : Service solver w a₀ α β p q A₀ B G D₁ O)
    (r : Supply w a₀ α C p A₀) (c : Canonical w n W)
    (iss : Uncut.Issuer F) (h : HotSolves solver) (b : Review.allWarm w α)
    (g : Charted n η χ' z')
    (patch : Patched n X y file q pin z')
    (p₀ : LocalFolio file β X root (finalPrices solver w n) q B J pin G₀)
    (region : Region X root f (currentPin n y))
    (v₀ : file = ledger n w.file.rows labels (jobOut solver w))
    (a : Charted n κ χ z) (v : Fallen n z T y δ)
    (clip : Clipped n y μ X) (l : ∀ (mask : Set (Fin n) → Bool → Prop) (χ' : Fin n → Bool) (i : Fin n),
      amount n w.file.tape χ' mask i = amount n (bundle y μ) χ' mask i)
    (bal : Light.Balanced (rowBits n w.file.rows) mask) (i : Fin n) :
    amount n η (rowBits n w.file.rows) mask i ≤ amount n κ (rowBits n w.file.rows) mask i := by
  by_cases t : i ∈ X
  · subst file
    obtain ⟨_,h₀⟩ := u.joined.kept
    have e := u.joined.count
    have m := (Needles.straight (raw_kept h₀ id) (raw_ripe β) (e.trans (raw_nodes _).symm)).1
    have j := Pieces.displayed_tape (z:=z') (file:=ledger n w.file.rows labels (jobOut solver w)) m
    have k₀ := Pieces.zone_of_tape h₀ e
    rw [p₀.zone] at k₀
    have z₀ := (Pieces.PatchedIn.active patch p₀ region g k₀).band j g
    refine le_trans (light_amount g (fun k hk v => z₀.source k hk i v t)) ?_
    refine le_trans (r.ready.light b c.first iss h rfl c.normal c.colored c.rise
      (y:=ledger n w.file.rows labels (jobOut solver w)) rfl (fun _ => rfl) bal i) ?_
    rw [l]
    exact light_amount clip.tape (fun k hk _ => v.lower a clip k hk)
  have z₀ := (Pieces.PatchedIn.passive patch p₀ region g a v).band a g
  exact light_amount g (fun k hk v => z₀.source k hk i v t)

theorem order_light (g : Order n d h y μ x labels mates inc X L τ f K C M)
    (r : Intro (request n d h y μ x labels mates inc) a₀ α y C q A₀ B₀ D)
    (e : Extracted y μ X τ.root (Uncut.change K M) M α P A₀)
    (v : Fallen n z T y δ)
    (c : Charted n κ χ z) (s : Clipped n y μ X)
    (o : Pine.Condition n (Cedar.replica n (leafPrice n z) κ) (fun _ => False))
    (j : leafPrice n y = leafPrice n z) (mask : Set (Fin n) → Bool → Prop) (χ' : Fin n → Bool) (i : Fin n) :
    amount n (request n d h y μ x labels mates inc).file.tape χ' mask i =
      amount n (bundle y μ) χ' mask i := by
  have t := g.lot
  have m := clipped_proper c v s o e (congrArg Prod.fst t.size)
    (fun i b => (congrFun j.symm i).trans (t.before i b))
  have a : Kept (orderTag n (bundle y μ)).Known false 0 α (leafValues n x)
      (evalAt n y.1.1.1.2) (shades n x) P A₀ :=
    e.kept.adjust (Branched.sign_odd _) (fun i b =>
      ⟨t.before i (e.zone ▸ b),rfl,congrFun
        (congrArg Branched.signs (t.colors.trans g.manifest.colors.symm)) _⟩)
  have p : shades n x = tones n d := congrArg Branched.signs g.manifest.colors
  rw [p] at a
  obtain ⟨Y₁,u⟩ := r.supply.kept
  have j₀ := r.played
  rw [← raw_zone α] at j₀
  have h₀ := preserved_upper (x:=x) (χ:=rowBits n d) (raw_kept a id)
    (e.count.trans (raw_nodes _).symm) (raw_kept u id) j₀ (fun _ _ => rfl) m

  let ξ := (request n d h y μ x labels mates inc).file.tape
  let η := bundle y μ
  change amount n ξ χ' mask i = amount n η χ' mask i
  unfold Express.amount
  apply sum_congr (show range ξ.1 = range η.1 from rfl)
  intro k d₀
  have d₁ : k < η.1 := mem_range.mp d₀
  have ga : Old.area n ξ k = Old.area n η k := h₀.group k d₁
  have gt : (ξ.2.1.2 k).2.2.2.1 = (η.2.1.2 k).2.2.2.1 := h₀.time k d₁
  have gp : (η.2.1.2 k).1 = (ξ.2.1.2 k).1 :=
    (h₀.same k ⟨d₁,fun ⟨_,_,w⟩ => w⟩).pin
  have e : Old.pin n η k = Old.pin n ξ k :=
    congrArg (fun k => if v : k < n then (⟨k,v⟩ : Fin n) else 0) gp
  rw [ga,gt,e]


end Pinnacle
end NR53.Repair.Actual.Middle.Veil
