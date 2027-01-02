import NR15.Tier.ShPatch

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Repair.Actual.Middle.Veil

open Matrix Finset Skew Skew.Hubs Front Wedge Wedge.Spin Phys Classical
open Phys.Reader Phys.Reader.Collect.ByOwner Branched Branched.Refill
open Ordinary Phase NR53.Repair.Actual.Forest
open Postorder Postorder.Split Contacts.Remap Observed
open Substitute.Pool Phys.Uncut Phys.Uncut.Timeline.Track
open NR15 NR15.Radius
variable {F : Type} [Field F] [DecidableEq F] {r h n m l o j d W : ℕ}
  {T : Selection r}
  {C K G D : Matrix (Fin n) (Fin n) F}
  {M N : (Fin n → F) →ₗ[F] (Fin n → F)} {g : Fin n → Fin n}
  {z : Cabinet F} {x y : Tableau F} {κ κ' : Replace.Packet F}
  {O : Form F (Fin n → F)}
  {α β γ : Spin.Structure (Fin n)} {π P Q : Fin n → ℤ}
  {side : Fin n → Bool} {Y : FamilyOut F (Fin n)}
  {A A₀ A₁ B : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {heads labels : Mem ℕ} {i k : Fin n}
variable [NeZero n] {solver : Sparse.Input F → Sparse.Stage F}
  {issuer : Issuer F} {op : Sparse.Diagonal F}

open NR15.Small.Screen.Dual.Terminal NR15.Small.Screen.Dual.Forecast.Sprint
open NR15.Reel NR15.Log NR15.Shoal
open NR53.Phys.Reader.Collect.Balance

variable {ι : Type*} {δ : ℝ} {u : ι → Review.Data F}
  {a₀ b₀ h₀ n₀ t₀ k₀ W₀ : ι → ℕ}
  {T₀ : ι → ℝ}

variable {root f : Fin n → Fin n} {σ π₀ : Fin n → ℤ} {X : Set (Fin n)}
  {mates : Mem ℕ} {b c : Bool}

variable {a : Fin n → Fin n} {p₀ : Fin n → ℤ} {L : Set (Fin n)}
  {u : Fin n → Fin n → F} {h₁ : Fin n → Pile F} {μ : Mem Bool}

variable {J : Matrix (Fin n) (Fin n) F} {fees inc : Mem ℤ}

variable {file : Refill.File F} {pin : Fin n → Fin n}
  {G₀ : Fin n → FamilyOut F (Fin n)} {R : ℕ} {Z : Grid F} {out : Rescan.Renew.Raise.Done F}

variable {J₀ : Matrix (Fin n) (Fin n) F}
open Branched.Rescan.Renew

variable {D₀ D₁ : Matrix (Fin n) (Fin n) F} {Y₀ Y₁ : FamilyOut F (Fin n)} {W' : (Fin n → F) →ₗ[F] (Fin n → F)}


open Branched.Rescan.Period
variable {z' : Cabinet F}


variable {K' : Matrix (Fin n) (Fin n) F}


namespace Patched
variable (p : Patched n X z file P pin z')
  (s : LocalFolio file β X root π P B J pin G₀)
  (w : Region X root f (currentPin n z))
  (t : Roots root (currentPin n z) (shade n z) (evalAt n z.1.1.1.2) (piles n z) K M)
include p s w t

theorem trees (v : Contained (currentPin n z) β)
    (a : ScopeEq X (currentPin n z) J (Uncut.change K' N))
    (b : ∀ i ∉ X, ∀ j ∉ X, Uncut.change K M i j = Uncut.change K' N i j)
    (m : ∀ i ∈ X, N (axis F i) = mat B (axis F i))
    (l : ∀ i ∉ X, N (axis F i) = M (axis F i)) (i : Fin n)
    (c : currentPin n z' i = i) :
    Phys.Tree (Uncut.change K' N) root (piles n z') i (part (currentPin n z') i)
      (fun i => N (axis F i)) := by
  by_cases h : i ∈ X
  · rw [p.live_part s w h c]
    have q := (p.on_pin h).symm.trans c
    have d := s.on_part h q
    have y := fixed_region w (s.at_pin h q).tree d
    refine (tree_local y ?_).change ?_ ?_
    · intro j t k u
      exact a j (d t) k (d u) (v _ _ ((s.same (d t) (d u)).mp
        ((show pin j = i from t).trans (show pin k = i from u).symm)))
    · intro j u
      exact .inl (congrArg Prod.snd (p.active j (d u)).2.2.symm)
    exact fun j u => (m j (d u)).symm
  rw [p.outside_part s w h]
  have q := (p.off_pin h).symm.trans c
  have d (j) (u : j ∈ part (currentPin n z) i) : j ∉ X :=
    fun y => h ((show currentPin n z j = i from u) ▸ (w.groups j).mp y)
  refine (tree_local (t.trees i q) ?_).change ?_ ?_
  · exact fun j u k r => b j (d _ u) k (d _ r)
  · exact fun j u => .inl (congrArg Prod.snd (p.other j (d j u)).2.2.symm)
  exact fun j u => (l j (d j u)).symm

theorem roots (v : Contained (currentPin n z) β)
    (a : ScopeEq X (currentPin n z) J (Uncut.change K' N))
    (b : ∀ i ∉ X, ∀ j ∉ X, Uncut.change K M i j = Uncut.change K' N i j)
    (m : ∀ i ∈ X, N (axis F i) = mat B (axis F i))
    (l : ∀ i ∉ X, N (axis F i) = M (axis F i))
    (e : shade n z = rowBits n file.rows)
    (h : Alt K') (u : Graded K' (shade n z) Bool.not) (y : Function.Injective N) :
    Roots root (currentPin n z') (shade n z') (evalAt n z'.1.1.1.2) (piles n z') K' N :=
  ⟨p.fixed s w t,h,p.shade_eq.symm ▸ u,y,p.trees s w t v a b m l,p.shelves s w t e,
    p.valid s w t,p.parity s w t⟩

end Patched

open Restart

def hubs (v : Roots root pin side P h₁ K M) :
    Hubs (localFamily (silent F n) pin 0) (Main pin) where
  ofAxis i := ⟨pin i,v.fixed _⟩
  hub := Subtype.val
  tip := Subtype.val
  own i := Subtype.ext i.property
  diff i := Ne.symm i.property
  cover i := by
    by_cases c : pin i = i
    · exact .inl c.symm
    exact .inr ⟨⟨i,c⟩,rfl⟩
  exists_tip i := by
    obtain ⟨_,s⟩ := v.shelves _ i.property
    obtain ⟨k,e,h⟩ := s.other
    exact ⟨⟨k,fun a => h (a.symm.trans e)⟩,Subtype.ext e⟩
  direction _ := rfl

theorem hub_part (v : Roots root pin side P h₁ K M) (k : Main pin) :
    {i | (hubs v).ofAxis i = k} = Reader.part pin k.val := by
  ext i
  exact ⟨fun h => congrArg Subtype.val h,fun h => Subtype.ext h⟩

theorem listed (v : Roots root (currentPin n z) (shade n z) (evalAt n z.1.1.1.2) (piles n z) K M)
    (u : ∀ {i j}, currentPin n z i = currentPin n z j → g i = g j) :
    Listed g root z K M := by
  refine ⟨_,_,inferInstanceAs (Fintype (Tips (currentPin n z))),
    inferInstanceAs (Fintype (Main (currentPin n z))),_,hubs v,
    ⟨v.alt,v.inject,v.trees,?_,v.valid,v.parity⟩,rfl,
    fun _ _ h => u (congrArg Subtype.val h)⟩
  obtain ⟨Y,a⟩ := v.shelfFamily
  refine ⟨outputs _ Y,fun k => ?_⟩
  rw [hub_part v k]
  exact a k.val k.property

end NR53.Repair.Actual.Middle.Veil
