import NR53.TieLabMidClockMeasure
import NR53.RestitchForest
import NR53.TieLabGlueFinal

/-! The same parent sweep that restores the full tableau also controls the reading cost. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Repair.Actual.Middle
open Matrix Finset Skew Skew.Hubs Front Wedge Phys Classical

section
variable {F U H Y : Type} [Field F] {n : ℕ} [Fintype U]
  {B : Family F (Fin n) U} {A : Hubs B H} {E : A.Resolution}
  {q : Fin n → Y} {K D : Matrix (Fin n) (Fin n) F}
  {x : Fin n → F} {t : U → F} {i j : Fin n} {k : H}
variable [DecidableEq F] {P₀ : H → FamilyOut F (Fin n)}
  {z z' : Cabinet F} {d P Q : Fin n → ℤ} {α : ℤ}
  {J G : Matrix (Fin n) (Fin n) F} {root : Fin n → Fin n} {color : Fin n → Bool}
  {M N W : (Fin n → F) →ₗ[F] (Fin n → F)}
variable {h : Fin n → Pile F} {l : Fin n → Fin n} {s p f : Fin n → ℤ}
  {C : Matrix (Fin n) (Fin n) F} {L : Set (Fin n)} {y : Fin n → Fin n → F}
  {X : Type} {τ : Reprice.Task X n}
variable {R T : ℕ}
variable {c : Fin n → Bool} {β : Fin n → F} {g : Fin n → Fin n} {b : Bool}
variable {r : Layer F n} {h' : Fin n → Pile F} {w : Fin n → Bool}
  {D₀ : Plate F n} {P₁ : FamilyOut F (Fin n)} {m : ℕ}
variable {a k₀ : ℕ} {v v' : Grid F} {e : Segment} {y₀ y₁ : Atlas F}
  {z₀ : Cabinet F} {ξ ξ' : ℕ → Fin n → F}
  {book book' : Mem Segment}
variable {S : Outline F n} {f₀ : Fin n → ℕ}
open Phys.Bands Branched.Rescan
variable {δ δ' : Fin n → ℕ} {x₀ x₁ : Pencil F}

section
variable {U₀ : Target F X n}

set_option maxHeartbeats 850000 in
theorem Corrected.measured {k : ℕ}
    (l : Corrected U₀ r.child r.price h' (transport r.change K) D y₀)
    (q : SoundAt r.top r.price r.child (transport r.change K))
    (b₀ : r.side = U₀.color)
    (m : ∀ i, r.hours i ≤ T) (t : AtRoot r e)
    (a : Rows ξ' (R+1) D y₀.1) (c : ShiftRows r ξ ξ' R) (j : Measured n k y₀.1) :
    Measured n (k+1) (climbUp y₀ R T e).1 := by
  obtain ⟨z,v⟩ := y₀
  obtain ⟨M,u,_⟩ := l.table
  exact (u.promote (root_fits l b₀ t) m q l.localD l.prices (root_color l b₀) (a.signal c)).measured j

end

/-! Track the same run-count invariant over the pending levels. -/
section

def Meter (color : Fin n → Bool) (T R : ℕ) (book : Mem Segment)
    (ξ : ℕ → Fin n → F) (g : Fin n → Fin n) (p : Fin n → ℤ)
    (h : Fin n → Pile F) (K : Matrix (Fin n) (Fin n) F) :=
  ∀ (X : Type) (U₀ : Target F X n), color = U₀.color →
    ∀ (D : Matrix (Fin n) (Fin n) F) (y : Atlas F),
      Corrected U₀ g p h K D y → Rows ξ R D y.1 →
      ∀ k, Measured n k y.1 → Measured n (k+R) (rewind T book R y).1

theorem Meter.step (l : Meter r.side T R book ξ r.top r.old h K)
    (q : SoundAt r.top r.price r.child (transport r.change K))
    (d₀ : Division r h h')
    (m : ∀ i, r.hours i ≤ T) (t : AtRoot r (book' R))
    (u : ∀ k < R, book' k = book k) (c : ShiftRows r ξ ξ' R) :
    Meter r.side T (R+1) book' ξ' r.child r.price h' (transport r.change K) := by
  intro X U₀ b D y z a k v
  obtain ⟨G,w,f⟩ := z.parent q d₀ b m t a c
  have j := z.measured q b m t a c v
  rw [rewind_step T u rfl,show k+(R+1) = k+1+R by omega]
  exact l X U₀ b G _ w f _ j

namespace Pencil

theorem LoadedAt.meter (u : Pencil.LoadedAt x₀ g color p h f₀)
    (v : Roots root g color p h K M)
    (q : Meter color T R x₀.saved (Pencil.vectors n x₀) g p h K)
    (b : Bool) (m : ∀ i, (nextLayer v b f₀).hours i ≤ T) :
    let y := x₀.take b R
    let r := nextLayer v b f₀
    Meter color T (R+1) y.saved (Pencil.vectors n y) r.child r.price
      (dropPile (scheduled h color b f₀) h g) (transport r.change K) := by
  have a := divide v (scheduled_select h g color b f₀)
  exact q.step (r:=nextLayer v b f₀) (a.siblings v) a m (u.save v b R)
    (fun _ e => Pencil.saved_prefix _ _ e) ⟨u.last v b R,fun _ e => u.previous v b e⟩

end Pencil

end

/-! Advance the run-count estimate together with the old path lengths. -/
def Watching (z : Cabinet F) (T R : ℕ) (S : Outline F n)
    (root : Fin n → Fin n) (J : Matrix (Fin n) (Fin n) F)
    (x : Pencil F) (δ : Fin n → ℕ) (g : Fin n → Fin n) :=
  ∃ p h K M f, Pencil.LoadedAt x g (shade n z) p h f ∧
    Roots root g (shade n z) p h K M ∧ Cursor z T g h f δ ∧
    Uncut.change K M = J ∧ startPrices h g p = leafPrice n z ∧
    Resume S (shade n z) T R x.saved (Pencil.vectors n x) g p h K ∧
    Meter (shade n z) T R x.saved (Pencil.vectors n x) g p h K

set_option maxHeartbeats 1100000 in
theorem Watching.further (l : Watching z T R S root J x₀ δ g) (b : Bool) :
    ∃ δ' g', Watching z T (R+1) S root J (x₀.take b R) δ' g' ∧
      Advanced z T (shade n z) b δ δ' g g' := by
  obtain ⟨p,h,K,M,f,u,v,c,m,e,q,l₀⟩ := l
  let r := nextLayer v b f
  let h' := dropPile (scheduled h (shade n z) b f) h g
  have y : Division r h h' := divide v (scheduled_select h g (shade n z) b f)
  obtain ⟨v',_,t⟩ := y.refine v
  have a : ∀ i, r.hours i ≤ f i := next_bounded c v b
  have w (i : Fin n) : r.hours i ≤ T := by
    have := c.remaining i
    exact (a i).trans (by omega)
  exact ⟨progress r δ,r.child,⟨r.price,h',_,_,balance r f,u.next v b R,v',
    y.next_cursor c a,t.trans m,y.origin.trans e,u.advance v q b w,u.meter v l₀ b w⟩,c.advance v b⟩

/-! Each measured stack after the local solve admits all return steps. -/
theorem Watching.round (l : Watching z T (2*R) S root J x₀ δ g)
    (c : reaches z T R δ) :
    ∃ δ' g', Watching z T (2*(R+1)) S root J ((x₀.take false (2*R)).take true (2*R+1)) δ' g' ∧
      reaches z T (R+1) δ' := by
  obtain ⟨_,_,a,u⟩ := l.further false
  obtain ⟨_,_,b,v⟩ := a.further true
  rw [Nat.mul_succ]
  exact ⟨_,_,b,both c u v⟩

theorem read_prefix (q : (Repair.printed z).1.1 = n) (u : Proper n z)
    (b : Roots root (currentPin n z) (shade n z) (evalAt n z.1.1.1.2) (piles n z) K M)
    (T R : ℕ) :
    ∃ δ g, Watching z T (2*R) (initial n z K) root (Uncut.change K M)
      (Pencil.passes z T R) δ g ∧ reaches z T R δ := by
  induction R with
  | zero => exact ⟨_,_,⟨_,_,_,_,_,Pencil.prepared q u T,b,Cursor.start u T,rfl,rfl,
      Resume.start _ _ _ _ (initial n z K),fun _ _ _ _ _ _ _ _ h => h⟩,fun _ _ _ => by simp⟩
  | succ k ih =>
    obtain ⟨_,_,a,y⟩ := ih
    exact a.round y

set_option maxHeartbeats 920000 in
theorem read_on (q : (Repair.printed z).1.1 = n) (u : Proper n z)
    (b : Roots root (currentPin n z) (shade n z) (evalAt n z.1.1.1.2) (piles n z) K M)
    (w : Separate L (currentPin n z) (piles n z)) (T : ℕ) :
    let y := Pencil.passes z T T
    ∃ C N, Terminal z T (initial n z K) root (Uncut.change K M) y C N ∧
      Separate L (currentPin n y.cabinet) (piles n y.cabinet) ∧
      Meter (shade n z) T (2*T) y.saved (Pencil.vectors n y)
        (currentPin n y.cabinet) (evalAt n y.price) (piles n y.cabinet) C := by
  obtain ⟨δ,g,⟨p,h,C,N,f,d,v,c,m,e,y,j⟩,a⟩ := read_prefix q u b T T
  have t := d.pin_eq
  have k := d.price
  have l := d.stack
  subst g p h
  exact ⟨C,N,⟨Pencil.pass_dims _ _ _,d.proper,v,m,e,fun i _ x => c.visible (b.valid i) a x,y⟩,
    w.thin c u v.fixed,j⟩

end

/-! Apply the pivot priority guarantee to all labels surviving the local sweep. -/
section
open Wedge.Spin Phys.Reader Phys.Reader.Collect.ByOwner Branched
open Ordinary Phase NR53.Repair.Actual.Forest
variable {F : Type} [Field F] [DecidableEq F] {r p h n : ℕ}
  {A : Mat F r p} {J V : Selection p} {S : Selection r}
  {w : Fin p → ℤ} {L : Prices r h} {d : ℕ} {v : Addr} {l : Answer}
  {τ : Reprice.Task (Ordinary.Name p S) n} {a : Layout p S n}
  {C K G D : Matrix (Fin n) (Fin n) F}
  {M N : (Fin n → F) →ₗ[F] (Fin n → F)} {g : Fin n → Fin n}
  {z : Cabinet F} {x y : Tableau F} {κ κ' : Replace.Packet F}
  {H : Form F (Fin n → F)}
  {α β γ : Spin.Structure (Fin n)} {π P Q : Fin n → ℤ}
  {side : Fin n → Bool} {Y : FamilyOut F (Fin n)}
  {A₀ A₁ B : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {heads labels : Mem ℕ} {i j : Fin n}
local notation "rc" => (Sum.inl : Fin p → Name p S)
open Postorder Postorder.Split Branched.Refill Branched.Rescan.Renew
open Phys.Reader.Collect.Balance
variable {old newer : Mem Bool} {cap : ℕ} {s : Raise.Batch F} {z' : Cabinet F}
  {C₀ : Matrix (Fin n) (Fin n) F}
open Contacts.Remap
variable {cuts : Postorder.Split.Table} {pos : Mem ℕ} {out : Raise.Done F}
  {ν : Reprice.Task (Ordinary.Name p S) n}
variable {file : Refill.File F} {pin : Fin n → Fin n}
  {G₀ : Fin n → FamilyOut F (Fin n)} {R : ℕ} {Z : Grid F}

section
open Substitute.Pool Phys.Uncut Phys.Uncut.Timeline.Track
variable {c : Fin p → ℤ} {solver : Sparse.Input F → Sparse.Stage F}
  {op : Sparse.Diagonal F} {T : ℕ} {a₀ : Pencil F} {Y₀ : Atlas F}

theorem Lower.ranked [NeZero n] (b : Lower τ A c L J l z x s K M)
    (v : shade n z = rowBits n s.rows)
    (m : Observe J (chosen p s.input.old) (chosen p s.input.next))
    (issuer : Issuer F) (g : Solves solver) :
    Glue.Ranked n (s.done solver).1 (s.done solver).2.1 := by
  obtain ⟨α,Q,B,D,h₀,k⟩ := b.board
  have f : Feed.Prefix n s.rows s.raw.2.1 := by
    intro i
    have q := congrFun (k.colors.trans v) i
    exact (congrArg (· = true) q).to_iff.trans decide_eq_true_iff
  exact (h₀.prepared m b.small).ordered issuer g f.first
    (Glue.ordered h₀.tape.played (fun _ _ => rfl))

end

/-! The projected pivot ordering and the resulting address trees refer to the same physical tape. -/
section
open Restitch

section
variable {q : ℕ} {tips : Mem ℕ}
  {a₁ : Fin n → Fin q → Prop} {ρ : ℕ → Fin n → ℕ}

theorem Post.ranked [NeZero n] (a : Post τ g out.1 out.2.1 β P B K H)
    (m : Glue.Ranked n out.1 out.2.1) (r₀ : d ≤ n) :
    Priority (folio n d labels out) n := by
  let y := Glue.plain n out.1 out.2.1
  have t : Glue.Covered y n 0 y.count β.zone := by
    obtain ⟨_,k⟩ := a.kept
    have e : y.count = β.nodes := a.size
    have h : Glue.Covered y n 0 β.nodes β.zone :=
      Glue.covered k (by rw [zero_add,e])
    rwa [e]
  exact (Glue.project (y:=folio n d labels out) (x:=y) (e:=Function.Embedding.refl (Fin n))
    m t (all_axes (x:=out.1) (κ:=out.2.1) r₀).slots
    (fun i _ => ⟨i,rfl⟩) (fun _ _ => rfl)).priority

theorem deck_order (f : file.width = n) (t : α.zone = Set.univ)
    {U : Fin n → Wedge.Recover.Tagged F (Fin n) (Fin q)}
    (v : Station file a₁ tips pin file.count α P Y g U) :
    Bands.Ordered n (deck file R Z) := by
  have m (i : Fin n) : i ∈ α.zone := by rw [t];trivial
  have w : piles n (deck file R Z) = file.pile n file.count := by
    funext i
    have b := i.isLt.trans_eq f.symm
    change file.towers i.val = _
    rw [Refill.File.towers,tab_in _ _ b,Refill.File.line,tab_in _ _ b]
    rfl
  have c : currentPin n (deck file R Z) = g := by
    funext i
    have b := i.isLt.trans_eq f.symm
    have a : file.heads i.val = (g i).val := by
      rw [Refill.File.heads,tab_in _ _ b,Refill.File.line,tab_in _ _ b]
      exact (v.live (m i)).head
    have h : (deck file R Z).1.1.1.1.2.1 i.val < n := a.trans_lt (g i).isLt
    rw [currentPin,dite_eq_left h]
    exact Fin.ext a
  intro i
  change Bands.Tree (shade n (deck file R Z)) (piles n (deck file R Z))
    {j | currentPin n (deck file R Z) j = currentPin n (deck file R Z) i}
    (currentPin n (deck file R Z) i)
  rw [w,c,deck_shade]
  exact (v.part _ (v.split.inside _ (m i))).bands

end

/-! Order the entire lower deck using the existing priority proof. -/
set_option maxHeartbeats 750000 in
theorem Tiled.ordered [NeZero n] (u : Tiled n d out β P B)
    (a : Post τ g out.1 out.2.1 β P B K H)
    (m : Glue.Ranked n out.1 out.2.1)
    (l : ∀ i, labels i.val = (Recording.label τ i).val) :
    Bands.Ordered n (discharge n d labels out R Z).1 := by
  let f := folio n d labels out
  have b := Retie.setup (τ:=τ) (y:=f) rfl u.rows l (a.ranked m u.rows)
  obtain ⟨Y,k⟩ := u.orders a labels
  obtain ⟨γ,T',w,t,q,_⟩ := k.orient (Actual.paired k.kept.taped.built a.pairs) (Branched.sign_odd _)
  obtain ⟨pin',Q,y⟩ := Restitch.complete b q (Retie.name_all t) (fun _ _ => rfl)
    (a.size.trans w.nodes.symm)
  exact deck_order rfl (w.zone.trans a.all) y

end

/-! The rewritten contact block seeds the first measured stack. -/
section
open Substitute.Pool Phys.Uncut Phys.Uncut.Timeline.Track
variable {c : Fin p → ℤ} {solver : Sparse.Input F → Sparse.Stage F}
  {op : Sparse.Diagonal F} {T : ℕ} {a₀ : Pencil F} {Y₀ : Atlas F}

set_option maxHeartbeats 900000 in
theorem Lower.start_measure [NeZero n] (b : Lower τ A c L J l z x s K M)
    (u : Roots (Recording.label τ) (currentPin n z) (shade n z)
      (evalAt n z.1.1.1.2) (piles n z) K M)
    (t : Separate (Restart.realm τ) (currentPin n z) (piles n z))
    (d₀ : s.rows ≤ n) (v : shade n z = rowBits n s.rows)
    (l : ∀ i, labels i.val = (Recording.label τ i).val)
    (m : Observe J (chosen p s.input.old) (chosen p s.input.next))
    (issuer : Issuer F) (g : Solves solver) (R : ℕ) (Z : Grid F) :
    Measured n 0 (workplace solver n z x s labels R Z).1 := by
  obtain ⟨α,Q,B,D,h,e⟩ := b.board
  obtain ⟨w,_,_,_,_,_,_,y⟩ := h.renewed m b.small issuer g
  obtain ⟨_,k⟩ := e.linked h y
  obtain ⟨β,a⟩ := k.post y.joined.sites u t
  have j := a.tiled d₀ y.sound (posted_direct w ((e.tint y).trans v))
  have f (V : Grid F) : Measured n 0 (discharge n s.rows labels (s.done solver) R V).1 :=
    initial_measure (file:=folio n s.rows labels (s.done solver)) rfl
      (j.ordered a (b.ranked v m issuer g) l) y.count
  exact f _

/-! Control the new reading cost through every saved level. -/
set_option maxHeartbeats 900000 in
theorem Challenge.measured_at [NeZero n]
    (e : Challenge τ A c L J l v d old newer labels T cap z x K M)
    (w : Terminal z T (initial n z K) (Recording.label τ)
      (Uncut.change K M) a₀ C N)
    (b : Books z (currentPin n a₀.cabinet) (piles n a₀.cabinet))
    (t : Separate (Set.range (Branched.layout τ).leg)
      (currentPin n a₀.cabinet) (piles n a₀.cabinet))
    (u : Meter (shade n z) T (2*T) a₀.saved (Pencil.vectors n a₀)
      (currentPin n a₀.cabinet) (evalAt n a₀.price) (piles n a₀.cabinet) C)
    (issuer : Issuer F) (g : Solves solver) :
    let s := batch n d p cap v old newer a₀.cabinet x
    Measured n (2*T) (rollback solver n a₀ x s labels T).1 := by
  have y := terminal_width w
  have q := same_width y e.width
  have r₀ := (congrArg Prod.snd y).trans e.rows
  obtain ⟨duty,ν,D,h₀,v₀,o⟩ := (e.lower w b t).retaken q r₀ e.bound w.typed
    (terminal_roots w) t (e.leaf.trans w.start.symm) (e.side.trans (same_shade y).symm)
    (e.physical.trans w.physical.symm) e.holds e.twin e.label e.observe issuer g (2*T) a₀.trials
  have side : shade n z = rowBits n d := by rw [row_bits,e.rows]
  have j := (e.lower w b t).start_measure (terminal_roots w) t e.bound
    ((same_shade y).trans side) e.label e.observe issuer g (2*T) a₀.trials
  have m := u _ _ side D _ v₀ o 0 j
  rw [zero_add] at m
  exact m

/-! The middle pass changes weights, tape and pending rows in a single recorded run. -/
set_option maxHeartbeats 980000 in
theorem Challenge.run [NeZero n]
    (e : Challenge τ A c L J l v d old newer labels T cap z x K M)
    (issuer : Issuer F) (g : Solves solver) :
    let a₀ := Pencil.passes z T T
    let s := batch n d p cap v old newer a₀.cabinet x
    let y := rollback solver n a₀ x s labels T
    Duty n a₀.cabinet x s (s.done solver) ∧
      Books z (currentPin n a₀.cabinet) (piles n a₀.cabinet) ∧
      Proper n a₀.cabinet ∧ Measured n (2*T) y.1 ∧
      ∃ ν D, Targeted τ A c L J l s (s.done solver) ν ∧
        Corrected (destination ν s (s.done solver)) (currentPin n z) (evalAt n z.1.1.1.2)
          (piles n z) K D y := by
  obtain ⟨_,_,h₀,t,b⟩ := read_on e.width e.proper e.roots e.separate T
  have j := (book_pass e.width e.proper e.roots e.ordered e.sums T T).books
  obtain ⟨d₀,k⟩ := e.rollback_at h₀ j t issuer g
  exact ⟨d₀,j,h₀.typed,e.measured_at h₀ j t b issuer g,k⟩

end

end

end NR53.Repair.Actual.Middle
