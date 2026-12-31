import NR53.TieLabSigns

/-! A simultaneous physical pivot changes the two signs of each toggled pair and no other pair sign. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Branched.Restart.ByOwner
open Rescan.Renew (Represents label)
open Matrix Finset Skew Skew.Hubs Wedge Front Phys Refill
open scoped Classical symmDiff
variable {F : Type} [Field F] [DecidableEq F] {n m d o b r p h : ℕ}
  {A : Mat F r p} {w : Fin p → ℤ} {J K : Selection p}
  {S T : Selection r} {L : Prices r h}
  {τ : Reprice.Task (Ordinary.Name p S) n}
  {i j k : Fin n} {x : Tableau F}
  {C B : Matrix (Fin n) (Fin n) F} {H D₀ : Form F (Fin n → F)}
  {f g : Fin n → Fin n} {π s q t : Fin n → ℤ}
  {P₀ Q₀ : FamilyOut F (Fin n)}
  {A₀ A₁ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {α β : Spin.Structure (Fin n)}
  {G R₀ : Fin n → FamilyOut F (Fin n)}
  {l u : Ordinary.Answer} {v : Addr}
variable {z : Depot F} {d₀ : Packing.IndexStack F} {a : Layout p S n}
open Phase
variable {y : ArchiveOut F}
variable {m₀ : Bool} {t : Replace.Packet F}
open Postorder
variable {D Y : Postorder.Job F} {g₀ : Fin n ≃ Fin D.width} {u₀ : Fin n ≃ Fin Y.width}
  {Z W : List (Fin n)} {cut len : ℕ → ℕ} {lag : Grid ℤ}
open Postorder.Split
variable {ι : Type*} {δ : ℝ} {Y₀ : Sheet F}
open Contacts.Remap
variable {S₀ : Table} {σ : ℝ}
open Rescan.Renew (amount amount_sign)

theorem changed_sign (g : Holds A w L J S a d v l x)
    (c : Masks u K T) (e : Tight A w L J S K T) (i : Fin p) :
    shades n (replace (revision n r p v l u x)) (a.leg (i,false)) =
      if i ∈ J ∆ K then -shades n x (a.leg (i,false)) else shades n x (a.leg (i,false)) := by
  obtain ⟨C,b,m,q,_⟩ := g.form
  obtain ⟨B,k,y,_⟩ := m.pivot g.cost e
  have f := Flip.correct (g.names.valid g.mask c m q e) k y.alt
  have k₀ : a.leg (i,false) ∈ a.used (J ∆ K) T ↔ i ∈ J ∆ K := by
    rw [Layout.used,List.mem_append,a.real,a.single]
    constructor
    · rintro (⟨j,h,t,z⟩|⟨j,_,z⟩)
      · rwa [show i = j from congrArg Prod.fst (a.pair z)]
      exact (a.apart _ _ z.symm).elim
    exact fun t => .inl ⟨i,t,false,rfl⟩
  have r₀ : shades n (replace (revision n r p v l u x)) =
      Spin.twist (a.used (J ∆ K) T) (shades n x) := by
    change signs (fun j : Fin n => (replace (revision n r p v l u x)).1.2.1 j.val) =
      Spin.twist _ (signs (fun j : Fin n => x.1.2.1 j.val))
    rw [show (fun j : Fin n => (replace (revision n r p v l u x)).1.2.1 j.val) =
      Spin.switched b (a.used (J ∆ K) T).reverse from funext f.color,side_change,funext q.color]
  simp only [r₀,Spin.twist,k₀]

/-! The stable permutation after a tight pivot places each original leg on exactly its new side. -/
set_option maxHeartbeats 2000000 in
theorem restart_sign (a₀ : Branched.Full A w L J S l (z,x,v) d₀)
    (c : Masks u K T) (e : Tight A w L J S K T) :
    let y := resume (sheet r p z v l u x)
    ∀ i : Fin p, amount y.1.1 y.1.2.2 i.val =
      if i ∈ J ∆ K then -amount z v i.val else amount z v i.val := by
  obtain ⟨n,τ,C,s,h,g,_,m⟩ := a₀.shared
  obtain ⟨N,_,_,_,_,_,_,_,_,_,_,k⟩ := a₀.ready
  have y : N = n := k.length.symm.trans h.filed.length
  subst N
  have t : Quotes.Exact z.1.1.1.1.1 (start z 0) x.2 := a₀.split
  change ∀ i : Fin p, (if (copy (sent (sheet r p z v l u x))).2.1.1 i.val <
      (copy (sent (sheet r p z v l u x))).1.rows then (1:ℤ) else -1) = _
  rw [sent_eq,h.filed.length]
  rw [h.filed.length] at t
  obtain ⟨α,a,_⟩ := h.archive k m t
  have tw : Twin (layout τ) (shades n x) := m.axes.symm ▸ m.pair
  have b : Reduced A w L J S (layout τ) z.1.1.1.1.2 v l (nowPrice n z) (initialArchive z)
      (normalized z x) := by
    rw [normalized,h.filed.length]
    exact a.peeled g tw
  obtain ⟨unit,t₀,gray⟩ := colors k h.filed a₀.sparse m
  let y := transition (revision n r p v l u (normalized z x).1,(normalized z x).2)
  have loc := locates (y:=y) h.filed b.1.names c e.sub
  have lit (j : ↥T) : y.1.1.2.1 (((layout τ).restrict e.sub).unit j).val = true :=
    (stable b.1 c e (not_unit _ _ e.sub j)).trans (unit ⟨j.val,e.sub j.property⟩)
  have gray' (j : ↥T) : y.1.1.2.1 (injectName τ e.sub (.inr j,true)).val = t₀ :=
    (stable b.1 c e (not_gate τ _ _ ⟨j.val,e.sub j.property⟩)).trans (gray _)
  obtain ⟨m',τ',e',u',_⟩ := loc.place lit ⟨t₀,gray'⟩ w K
  intro i
  have A₁ := congrFun (ztones (x:=(copy (request r p z v u y)).1) u'.assigned)
    ((layout τ').leg (i,false))
  rw [Function.comp_apply,u'.maps.pair] at A₁
  change shades n (replace (revision n r p v l u (normalized z x).1))
    ((layout τ).leg (i,false)) = tones m' (copy (request r p z v u y)).1.rows _ at A₁
  rw [changed_sign b.1 c e,show shades n (normalized z x).1 = s from m.axes,
    ← amount_sign h.filed g.names] at A₁
  change (if (copy (request r p z v u y)).2.1.1 i.val <
    (copy (request r p z v u y)).1.rows then (1:ℤ) else -1) = _
  rw [u'.names.tip, A₁]
  simp only [tones,signs,rowBits,decide_eq_true_eq]

end NR53.Branched.Restart.ByOwner
