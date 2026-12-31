import NR53.TieLabPeel

/-! Original-pair owners pass through both coordinate deletion and the orientation chosen in the postorder bridge. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Branched.Restart.ByOwner
open Rescan.Renew (Represents label)
open Matrix Finset Skew Skew.Hubs Wedge Front Phys Refill
open scoped Classical symmDiff

section
variable {F : Type} [Field F] [DecidableEq F] {n m d o r p h : ℕ}
  {A : Mat F r p} {w : Fin p → ℤ} {J K : Selection p}
  {S T : Selection r} {L : Prices r h}
  {τ : Reprice.Task (Ordinary.Name p S) m}
  {a : Layout p S n} {e : Fin m ↪ Fin n} {V : Selection p}
  {i j k : Fin n} {x : Shrink F}
  {C B : Matrix (Fin n) (Fin n) F} {H D₀ : Form F (Fin n → F)}
  {f g : Fin n → Fin n} {π s q t : Fin n → ℤ}
  {P₀ Q₀ : FamilyOut F (Fin n)}
  {A₀ A₁ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {α β : Spin.Structure (Fin n)}
  {G R₀ : Fin n → FamilyOut F (Fin n)}
  {l : Ordinary.Answer} {v : Addr}
variable {side₀ : Fin n → Bool} {γ : Spin.Structure (Fin m)}
  {y : Package F} {M : Form F (Fin m → F)} {A₂ : Ext F (Fin m → F) ≃ₗ[F] Ext F (Fin m → F)}
  {P₂ : FamilyOut F (Fin m)} {c : Mem F} {root : Mem ℕ}
open Spin.Crop

set_option maxHeartbeats 1000000 in
theorem bridge {v₀ : Addr} {z₀ : Depot F} (z : Placed τ a e x v c) (t : ∀ i, τ.toll (.inl i) = pairFee J w i)
    (u : Holds A w L J S a d v₀ l x.2.1) (b : Archived a α q x.2.1 true x.2.2)
    (y : Twin a (shades n x.2.1)) (o : Represents z₀ v₀ a α) :
    ∃ γ P₂ A₂ M, AlignedFile A w L J S l τ (arrange x v c) γ (q ∘ e) P₂ A₂ M ∧
      Represents z₀ v₀ (layout τ) γ := by
  obtain ⟨C,s,basis,r,_⟩ := u.form
  obtain ⟨P₀,A₀,H,g,h,j,k⟩ := b.stored
  have w₀ : leafBits n x.2.1 = s := funext r.color
  subst s
  rw [same_board r] at k
  have a' := z.assigned
  obtain ⟨β,Q,D,f,v',d₀,a₁⟩ := a'.rebuild r (z.maps.includes b.sites) g b.length j k
  have area := z.maps.zone f b.sites
  have legs := z.maps.ends b.sites g.taped.built f
  obtain ⟨γ,Q₂,g',t',e',_⟩ := v'.orient legs (Refill.odd _ _)
  have s' : γ.nodes = α.nodes := g'.nodes.trans f.nodes
  have x₀ : topForm (H.pull (incl F e)) D = C.submatrix e e :=
    (d₀.physical H).trans (congrArg (fun X => Matrix.submatrix X e e) k)
  have r' := a'.board r
  rw [a'.rows_first] at r'
  refine ⟨γ,Q₂,D,H.pull (incl F e),⟨a'.bound,g'.zone.trans area,z.head,e',t',
    b.length.trans s'.symm,a₁,?_,?_,g'.blank (f.blank j),z.light,z.names,z.mark,
    u.mask,?_,z.uniform,?_,?_,same_rate a' z.maps u.cost,t⟩,?_⟩
  · intro i w
    have m : e i ∉ α.zone := f.mem.not.mp (area.symm ▸ w)
    change q (e i) = leafFees _ x.table i
    rw [a'.fees]
    exact b.other _ m
  · change Wedge.Legal (q ∘ e) (tones m x.rows) (H.pull (incl F e))
    rw [← ztones a']
    exact Spin.Crop.legal e h
  · rw [x₀]
    exact r'
  · change Twin (layout τ) (tones m x.rows)
    rw [← ztones a']
    exact z.maps.twin y
  · rw [x₀]
    exact z.maps.basis basis
  · intro i j
    rw [o,g'.same,f.together,z.maps.pair,z.maps.pair]

/-! Attach the same top partition to the physical restart package. -/
section
variable {z : Request F} {f₀ : Ordinary.Name p S × Bool ↪ Fin n}

def Linked (A : Mat F r p) (w : Fin p → ℤ) (L : Prices r h) (J : Selection p)
    (S : Selection r) (l : Ordinary.Answer) (z : Depot F) (v : Addr) (y : Package F) :=
  ∃ (m : ℕ) (τ : Reprice.Task (Ordinary.Name p S) m)
    (γ : Spin.Structure (Fin m)), ∃ q P₂ A₂ M, Supports A w L J S l τ y γ q P₂ A₂ M ∧
    Represents z v (layout τ) γ

set_option maxHeartbeats 900000 in
theorem rebuild {z₀ : Depot F} (u : Locates z.1 a f₀)
    (lit : ∀ j, z.2.1.1.2.1 (a.unit j).val = true)
    (gray : ∃ b, ∀ j : ↥S, z.2.1.1.2.1 (f₀ (.inr j,true)).val = b)
    (b : Holds A w L J S a d v l z.2.1) (c : Archived a α q z.2.1 true z.2.2)
    (y : Twin a (shades n z.2.1)) (o : Represents z₀ v a α) :
    Linked A w L J S l z₀ v (clean (package (copy z))) := by
  obtain ⟨m,τ,e,t,g⟩ := u.place lit gray w J
  obtain ⟨γ,P₂,A₂,M,r,k⟩ := bridge t g b c y o
  exact ⟨m,τ,γ,_,_,_,_,r.clean,k⟩

end

end

/-! Read back the top partition from the contacts and stacks built by the final replay. -/
section
variable {F : Type} [Field F] [DecidableEq F] {n m d o b r p h : ℕ}
  {A : Mat F r p} {w : Fin p → ℤ} {J K : Selection p}
  {S T : Selection r} {L : Prices r h}
  {τ : Reprice.Task (Ordinary.Name p S) n}
  {i j k : Fin n} {x : Refill.File F}
  {C B : Matrix (Fin n) (Fin n) F} {H D₀ : Form F (Fin n → F)}
  {f g : Fin n → Fin n} {π s q t : Fin n → ℤ}
  {P₀ Q₀ : FamilyOut F (Fin n)}
  {A₀ A₁ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {α β : Spin.Structure (Fin n)}
  {G R₀ : Fin n → FamilyOut F (Fin n)}
  {l : Ordinary.Answer} {v : Addr}
variable {c : Mem F} {y : Package F} {M : Grid F}
open Postorder.Split Contacts.Remap
variable {S₀ : Table} {X : Shrink F} {U : Copy F} {ι : Type*} {σ δ : ℝ}

theorem defined (u : Supports A w L J S l τ y α q P₀ A₀ H) :
    Represents (convert y).1 (convert y).2.2 (layout τ) α := by
  obtain ⟨f,G,z⟩ := u.full
  intro i j
  change y.1.heads (y.2.1.1 i.val) = y.1.heads (y.2.1.1 j.val) ↔ _
  rw [u.listed.tip,u.listed.tip,z.head,z.head]
  exact ⟨fun h => z.together _ ⟨_,rfl⟩ _ ⟨_,rfl⟩ (Fin.ext h),
    fun h => congrArg Fin.val (z.group _ _ h)⟩

theorem Linked.refold {z : Depot F}
    (b : Linked A w L J S l z v (clean (package U))) (t : Divided U.1 S₀) :
    ∀ i j : Fin p, label z v i.val = label z v j.val ↔
      label (convert (refolded U S₀)).1 (convert (refolded U S₀)).2.2 i.val =
      label (convert (refolded U S₀)).1 (convert (refolded U S₀)).2.2 j.val := by
  obtain ⟨_,_,_,_,_,_,_,a,h⟩ := b
  intro i j
  exact (h _ _).trans ((defined (a.refold t)) _ _).symm

end

/-! Top membership survives normalization, transition, reconstruction and final replay. -/
section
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

set_option maxHeartbeats 2000000 in
theorem linked (a₀ : Branched.Full A w L J S l (z,x,v) d₀)
    (c : Masks u K T) (e : Tight A w L J S K T) :
    Linked A w L K T u z v (refresh (sent (sheet r p z v l u x))) := by
  obtain ⟨n,τ,C,s,h,g,_,m⟩ := a₀.shared
  obtain ⟨N,_,_,_,_,_,_,_,_,_,_,k⟩ := a₀.ready
  have y : N = n := k.length.symm.trans h.filed.length
  subst N
  have t : Quotes.Exact z.1.1.1.1.1 (start z 0) x.2 := a₀.split
  rw [sent_eq,h.filed.length]
  rw [h.filed.length] at t
  obtain ⟨α,a,o⟩ := Rescan.Renew.archive h k g.names m t
  have tw : Twin (layout τ) (shades n x) := m.axes.symm ▸ m.pair
  have b : Holds A w L J S (layout τ) z.1.1.1.1.2 v l (normalized z x).1 ∧
      ∃ β, Archived (layout τ) β (nowPrice n z) (normalized z x).1 false (normalized z x).2 ∧
        Represents z v (layout τ) β := by
    rw [normalized,h.filed.length]
    exact Rescan.Renew.peeled a g o tw
  obtain ⟨β,r₀,o₀⟩ := b.2
  obtain ⟨q',r',_⟩ := r₀.change b.1 c e
  obtain ⟨unit,t₀,gray⟩ := colors k h.filed a₀.sparse m
  let y := transition (revision n r p v l u (normalized z x).1,(normalized z x).2)
  have loc := locates (y:=y) h.filed b.1.names c e.sub
  have lit (j : ↥T) : y.1.1.2.1 (((layout τ).restrict e.sub).unit j).val = true :=
    (stable b.1 c e (not_unit _ _ e.sub j)).trans (unit ⟨j.val,e.sub j.property⟩)
  have gray' (j : ↥T) : y.1.1.2.1 (injectName τ e.sub (.inr j,true)).val = t₀ :=
    (stable b.1 c e (not_gate τ _ _ ⟨j.val,e.sub j.property⟩)).trans (gray _)
  exact rebuild loc lit ⟨t₀,gray'⟩ (b.1.next c e) r'.1 (b.1.twins tw c e) o₀

set_option maxHeartbeats 1400000 in
theorem preserved (a₀ : Branched.Full A w L J S l (z,x,v) d₀)
    (b₀ : anchored z) (c : Masks u K T) (e : Tight A w L J S K T) :
    let y := resume (sheet r p z v l u x)
    ∀ i j : Fin p, label z v i.val = label z v j.val ↔
      label y.1.1 y.1.2.2 i.val = label y.1.1 y.1.2.2 j.val := by
  let y := sheet r p z v l u x
  exact (linked a₀ c e).refold (U:=copy (sent y)) (S₀:=clips y) (pressOK a₀ b₀ c e).clipped.1

end

end NR53.Branched.Restart.ByOwner
