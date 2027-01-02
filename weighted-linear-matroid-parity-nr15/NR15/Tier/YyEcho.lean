import NR15.Tier.YxEcho
import NR15.Tier.MdRead
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Recovery.Mid.Fir.Fast
open Contacts Finset
open NR53.Branched Rescan.Period Rescan.Period.Partition Phys Wedge Wedge.Recover
open Wedge.Spin Wedge.Spin.Deferred Wedge.Spin.Deferred.Nested
open Matrix Skew
open scoped Classical
variable {n : ℕ} {F : Type} [Field F] [DecidableEq F]
  {α : Structure (Fin n)} {c : Upper (Fin n)}
  {π f σ : Fin n → ℤ} {root pin ρ : Fin n → Fin n}
  {s : Fin n → Bool} {r : Bool}
  {P : FamilyOut F (Fin n)}
  {A₀ : Wedge.Ext F (Fin n → F) ≃ₗ[F] Wedge.Ext F (Fin n → F)}
  {A : Form F (Fin n → F)} {i j : Fin n}

open Book.Double
variable {u : Supply F} {live : Mem Bool} {δ : ℝ} {solve : Book.Solver F} {k : ℕ}

open NR15.Tier.Track NR15.Height

open Phys.Reader.Collect.Balance
open NR53.Postorder.Split.Pages.Compressed
variable {M : Mem (Front.Pile F)} {D : ℕ} {J : Type*} {T : J → ℝ}
open Segments Substitute Substitute.Pool

variable {a : Fin n} {h : Kit n u}



theorem Anchored.fragment {R₀ : Set (Fin n) → Prop} (e : Anchored n R₀ u root c a σ f P A₀) :
    Fragment n u root c a σ f P A₀ := by
  obtain ⟨t,l,r,ρ,π,P₁,A₁,A,v,hv,child,pos,held,allow,legal,off,cross,
    small,range,all,entry,data,rfl,rfl,y,z,w,before,later,finish⟩ := e.reaches
  exact ⟨e.odd,t,l,r,ρ,π,.raise child pos held allow legal off cross small range all entry data,
    y,z,w,entry.pin,before,later⟩

end NR53.Recovery.Mid.Fir.Fast
namespace NR53.Wedge.Spin.Deferred.Thaw.Fast
open Matrix Finset Module Skew Substitute Substitute.Pool Wedge.Recover
open NR53.Recovery NR53.Branched
open NR53.Wedge.Spin.Deferred.Ledger
open NR53.Wedge.Spin.Deferred.Nested
open NR53.Recovery.Mid.Fir
open scoped Classical
variable {F V : Type} [Field F] [DecidableEq F] [Fintype V] [DecidableEq V]
  {n k v : ℕ} {δ : ℝ} {J : Type*} {T : J → ℝ}
  {B : Base V n} {D : V → Act F n} {d : Desk F} {u : Supply F}
  {Γ : V → Upper (Fin n)} {O : V → FamilyOut F (Fin n)}
  {U : V → Wedge.Ext F (Fin n → F) ≃ₗ[F] Wedge.Ext F (Fin n → F)}
  {H : Form F (Fin n → F)} {root : Fin n → Fin n} {s : Fin n → Bool}
  {solver : Book.Solver F} {C : ℕ}

open NR53.Recovery.Mid.Fir.Fast NR15.Tier.Track
variable {O₀ : V → FamilyOut F (Fin n)}
  {Q : V → Tagged F (Fin n) (Fin n)} {Δ : Finset (Fin n)}
  {b : Wedge.Ext F (Fin n → F)} {S : Set V}
  {w : V → Fin u.1.2.1} {m t : V → ℕ}

variable {x : NR53.Recovery.Mid.Fir.Fast.Deck F} {h : Kit n u}



variable {R₀ : V → Set (Fin n) → Prop}

theorem echoed (r : Arrival n u d B D Γ U O k s H root)
    (z : ∀ g, ∀ ⦃Δ w b x y⦄, O₀ g w b x y → Chose Δ (Γ g).zone (U g) x → R₀ g Δ)
    (e : Every (offers B D Γ U O₀) Set.univ Δ b) (nz : b ≠ 0) (g : V) :
    R₀ g Δ := by
  have f := fits r O₀
  obtain ⟨J,x,y,o,u,q⟩ := extract e f nz g
  unfold offers at o
  rw [physical_send] at o
  obtain ⟨x,y,⟨v,⟨X,a⟩⟩,rfl,rfl⟩ := o
  refine z g v ⟨X,a.nodup,?_,a.equation⟩
  intro i
  rw [a.labels,r.zones]
  simpa [footprint] using q i

set_option maxHeartbeats 1750000 in
theorem servedEcho [NeZero n] (r : Arrival n u d B D Γ U O k s H root)
    (q : ∀ g, Anchored n (R₀ g) u root (Γ g) (B.axis g) B.side (B.price g) (O g) (U g))
    (pl : Placed h x) (e : 0 < δ) (g : Book.Double.Solves δ solver C) :
    let y := extractAll solver (x,d)
    (∃ b, Every (offers B D Γ U O) Set.univ (chosen n y) b ∧ vac (H.C b) ≠ 0) ∧
      Global (orderTag n u.1.2) (payline u 0) (chosen n y) ∧
      (∀ g, R₀ g (chosen n y)) ∧
      Approved δ solver C (x,d) (ledgerTime δ n h.k (shade n u).card k (tally s)
        (Fintype.card V) (chosen n y).card) := by
  choose m w O₀ sub ticket interval total kept using fun i =>
    NR53.Recovery.Mid.Fir.Fast.readEcho r.wake pl (q i) (by rw [r.zones];exact B.mem _)
  have a : Tickets h x w B Γ U O₀ := ticket
  have z := (enter_book r pl a δ).account (scope r pl a e) g e (fits r O₀)
  obtain ⟨v,proof,ok⟩ := z.1
  have v₀ : v ≠ 0 := fun p => ok (by rw [p,map_zero,map_zero])
  have j := r.closed.charges (t:=tally s) le_rfl
  have t : 1 ≤ (n+1:ℝ)*((tally s:ℝ)+1) :=
    one_le_mul_of_one_le_of_one_le (le_add_of_nonneg_left (Nat.cast_nonneg _))
      (le_add_of_nonneg_left (Nat.cast_nonneg _))
  refine ⟨⟨v,pick proof sub,ok⟩,rates r interval total proof v₀,echoed r kept proof v₀,
    t.trans (le_max_left _ _),?_,j.1.trans (le_max_left _ _),j.2.trans (le_max_left _ _),
    ⟨_,z.2,le_max_right _ _⟩⟩
  change (x.1.2:ℝ) ≤ _
  rw [pl.width]
  exact (r.closed.width ▸ j.1).trans (le_max_left _ _)

open NR53.Phys.Reader.Collect.Balance NR53.Postorder.Split.Pages.Compressed
open NR53.Recovery.Mid.Fir.Fast.Segments
variable {M : Mem (Front.Pile F)} {j : ℕ}


set_option maxHeartbeats 1200000 in
theorem launchEcho [NeZero n] {c : Upper (Fin n)} {ρ : Fin n → Fin n}
    {π f : Fin n → ℤ} {s₀ : Fin n → Bool} {P : FamilyOut F (Fin n)}
    {A₀ : Wedge.Ext F (Fin n → F) ≃ₗ[F] Wedge.Ext F (Fin n → F)}
    (a : Rooted n u c root ρ π f s₀ P A₀)
    (c₀ : Closing d (.refl _) B D k s H)
    (b : ∀ g, (Γ g).zone = B.area g)
    (q : ∀ g, Anchored n (R₀ g) u root (Γ g) (B.axis g) B.side (B.price g) (O g) (U g))
    (r : Uses n u.1.2 M) (l : Bounded M n j)
    (small : Phys.Bands.Compact n u.2.1 u.1.2)
    (e : 0 < δ) (ok : Book.Double.Solves δ solver C) :
    let x := ((skin u,M),d)
    let y := expose solver x
    (∃ b, Every (offers B D Γ U O) Set.univ (chosen n y) b ∧ vac (H.C b) ≠ 0) ∧
      Global (orderTag n u.1.2) π (chosen n y) ∧
      (∀ g, R₀ g (chosen n y)) ∧
      (ends u).1 ≤ 4*(shade n u).card + 2 ∧
      Licensed δ solver C x (time δ n u.1.2.1 (shade n u).card k (tally s)
        (Fintype.card V) j (ends u).1 (chosen n y).card) := by
  have h : Arrival n u d B D Γ U O k s H root := ⟨a.prepared,c₀,b,fun g => (q g).fragment⟩

  obtain ⟨_,t⟩ := a.upper
  have g := certified t a.length small
  have shape := columns t a.length
  have pl := placed h.wake.plan g r shape
  have width := Segments.size g a.width
  obtain ⟨res,z,kept,f⟩ := servedEcho h q pl e ok
  rw [a.prices] at z
  refine ⟨res,z,kept,width,⟨j,?_,?_⟩,?_,⟨_,f,le_max_right _ _⟩⟩
  · change Bounded M u.1.1 j
    rw [a.width]
    exact l
  · change batchTime u.1.1 u.1.2.1 (shade u.1.1 u).card j ≤ _
    rw [a.width]
    exact le_max_left _ _
  change (ends (skin u)).1 ≤ 4*(shade u.1.1 u).card + 2
  rw [ends_skin,a.width]
  exact width

end NR53.Wedge.Spin.Deferred.Thaw.Fast

