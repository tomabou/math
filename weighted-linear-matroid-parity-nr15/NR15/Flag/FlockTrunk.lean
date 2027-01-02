import NR15.Flag.FlockStock
noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace NR15.Flag.Aux.Ridge
open NR53 NR53.Packing NR53.Phys NR53.Phys.Bands NR53.Front NR15.Run
open NR15.Tier Finset Module NR15.Flag.Numerical NR15.Flag.Ordered
open NR15.Tier.Fold (Slot Body Child)
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F]
    {N K i j k l n o r₀ : ℕ} {x : Cabinet F} {p : Level.Sound N x}
    {q q₀ q₁ r u z : Slot x}
    {a : Fin N} {c d : Bool}
namespace Flock

open NR53.Skew
variable {R J S t : ℕ} {s : Fin N → ℤ} {ξ : Mem ℕ} {code : Epoch.Codes}
    {t₀ : Slot x → ℕ} {A A' C C' : Slot x → Mix.Reg F N}
    {M M' : Ramp.Rack.ListAt} {Y Y' : Fin N → Fin N → F} {v w : Fin N → F}
    {D : Slot x → Prop}

open Ramp.Rack Station.Menu
open NR15.Root
variable {a₀ a₁ : Mix.Shelf} {H : Mix.Reg F N}

def fuel (K J : ℕ) := (18*J+2)*(2*logFactor K+1)+11
structure Fits (p : Level.Sound N x) (s : Fin N → ℤ) (K R J S : ℕ) : Prop where
  dye : Paint x s
  dim : N ≤ K
  size : Level.count x ≤ R
  cols : R ≤ K
  slots : extentCount x ≤ 7*R
  space : fuel K J ≤ S

structure Framed (p : Level.Sound N x) (K J : ℕ) (t₀ : Slot x → ℕ)
    (q : Slot x) (P : Mix.Reg F N) (a₀ : Mix.Shelf) : Prop extends Secure p K t₀ q P where
  records : Mix.Records a₀ P
  length : ∀ c, (Mix.get a₀ c).1 ≤ (18*J+2)*rows p q c

def blank : Mix.Shelf := ((0,fun _ => 0),(0,fun _ => 0))
theorem empty (p : Level.Sound N x) (K J : ℕ) (t₀ : Slot x → ℕ) (q : Slot x) :
    Framed p K J t₀ q ⊥ blank :=
  ⟨⟨fun _ _ _ _ _ h => False.elim h,fun _ _ _ h => False.elim h⟩,
    by intro c i;cases c <;> simp [Mix.member,Mix.get,blank,Tile.names],
    by intro c;cases c <;> exact Nat.zero_le _⟩

structure Trunk (p : Level.Sound N x) (K J : ℕ) (t₀ : Slot x → ℕ)
    (A : Slot x → Mix.Reg F N) (M : ListAt) : Prop where
  branch : ∀ q : Slot x, root p q → Framed p K J t₀ q (A q) (atIds M q.val)
  other : ∀ q : Slot x, ¬root p q → atIds M q.val = blank

def setAt (M : ListAt) (k : ℕ) (a : Mix.Shelf) : ListAt := (store M.1 k a.1,store M.2 k a.2)
def clear : ListAt := (fun _ => blank.1,fun _ => blank.2)

theorem initial (p : Level.Sound N x) (K J : ℕ) (t₀ : Slot x → ℕ) :
    Trunk p K J t₀ (fun _ => ⊥) clear := ⟨fun q _ => empty _ _ _ _ _,fun _ _ => rfl⟩

@[simp] theorem update_at (M : ListAt) (k : ℕ) (a : Mix.Shelf) :
    atIds (setAt M k a) k = a := by simp [setAt,atIds,store]
theorem update_off (M : ListAt) (k : ℕ) (a : Mix.Shelf) (h : i ≠ k) :
    atIds (setAt M k a) i = atIds M i := by simp [setAt,atIds,store,h,h.symm]

namespace Trunk
variable (m : Trunk p K J t₀ A M)
include m

theorem replace {A' : Slot x → Mix.Reg F N} (q₂ : root p q)
    (a : Framed p K J t₀ q (A' q) a₀) (e : ∀ r, r ≠ q → root p r → A r = A' r) :
    Trunk p K J t₀ A' (setAt M q.val a₀) := by
  constructor
  · intro r v
    by_cases y : r = q
    · rw [y,update_at];exact a
    rw [update_off _ _ _ (Fin.val_ne_of_ne y),← e r y v]
    exact m.branch r v
  intro r v
  rw [update_off _ _ _ (Fin.val_ne_of_ne (show r ≠ q from fun y => v (y.symm ▸ q₂)))]
  exact m.other r v

theorem secure (r) (v : root p r) : Secure p K t₀ r (A r) := (m.branch r v).toSecure

theorem records : Mix.Records (unionAt (M,0,extentCount x)) (pool p A (fun _ => True)) := by
  intro c j
  rw [lists]
  simp only [Nat.zero_add]
  constructor
  · rintro ⟨i,h,e⟩
    let q : Slot x := ⟨i,h⟩
    by_cases v : root p q
    · obtain ⟨w,l⟩ := ((m.branch q v).records c j).mp e
      exact ⟨w,q,v,trivial,l⟩
    have g : atIds M i = blank := m.other q v
    rw [g] at e
    cases c <;> simp [Mix.member,Mix.get,blank,Tile.names] at e
  rintro ⟨w,q,v,_,l⟩
  exact ⟨q.val,q.isLt,(m.branch q v).records.here l⟩

theorem tally (fit : Fits p s K R J S) (c : Bool) :
    Mix.tally (batch (M,0,extentCount x) c) + 4*Cloth.width K R c ≤ S*Cloth.width K R c := by
  let W := Cloth.width K R c
  have k : R ≤ W := by cases c;exact fit.cols;exact le_rfl
  have d (z : ℕ) : ∑ q ∈ layer p z, rows p q c ≤ W := by
    cases c
    · exact (total_width p z).trans fit.dim
    exact (total_black p z).trans fit.size
  have l (q : Slot x) : (Mix.get (atIds M q.val) c).1 ≤
      if root p q then (18*J+2)*rows p q c else 0 := by
    split
    · rename_i g
      exact (m.branch q g).length c
    rename_i g
    rw [m.other q g]
    cases c <;> exact le_rfl
  rw [sized]
  simp only [Nat.zero_add,sum_add_distrib,sum_const,card_range,smul_eq_mul,mul_one]
  rw [← Fin.sum_univ_eq_sum_range (f:=fun i => (Mix.get (atIds M i) c).1)]
  have h : ∑ q : Slot x, (Mix.get (atIds M q.val) c).1 ≤
      (18*J+2)*((2*logFactor N+1)*W) := by
    apply (sum_le_sum (fun q _ => l q)).trans
    rw [← sum_filter,← mul_sum]
    exact Nat.mul_le_mul_left _ (enough p _ d)
  have y := logFactor_mono fit.dim
  have v := Nat.mul_le_mul_right W ((show (18*J+2)*(2*logFactor N+1)+11 ≤ fuel K J by
    exact Nat.add_le_add_right (Nat.mul_le_mul_left _ (by omega)) _).trans fit.space)
  rw [add_mul,Nat.mul_assoc] at v
  change (∑ q : Slot x, (Mix.get (atIds M q.val) c).1) + extentCount x + 4*W ≤ S*W
  have := fit.slots
  omega

end Trunk
end Flock
end NR15.Flag.Aux.Ridge

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace NR15.Flag.Aux.Ridge
open NR53 NR53.Packing NR53.Phys NR53.Phys.Bands NR53.Front NR15.Run
open NR15.Tier Finset Module NR15.Flag.Numerical NR15.Flag.Ordered
open NR15.Tier.Fold (Slot Body Child)
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F]
    {N K i j k l n o r₀ : ℕ} {x : Cabinet F} {p : Level.Sound N x}
    {q q₀ q₁ r u z : Slot x}
    {a : Fin N} {c d : Bool}
namespace Flock

open NR53.Skew
variable {R J S t : ℕ} {s : Fin N → ℤ} {ξ : Mem ℕ} {code : Epoch.Codes}
    {t₀ : Slot x → ℕ} {A A' C C' : Slot x → Mix.Reg F N}
    {M M' : Ramp.Rack.ListAt} {Y Y' : Fin N → Fin N → F} {v w : Fin N → F}
    {D : Slot x → Prop}

open Ramp.Rack Station.Menu
open NR15.Root
variable {a₀ a₁ : Mix.Shelf} {H : Mix.Reg F N}

abbrev Labels := ℕ × ℕ × Mem ℕ × Epoch.Codes
def labels (N : ℕ) (x : Cabinet F) (ξ : Mem ℕ) (code : Epoch.Codes) : Labels :=
  (N,min N (Level.count x),ξ,code)
def key (u : Labels) (d : Bool) := if d then u.2.2.1 else Epoch.raw u.2.2.2
def lands (u : Labels) (c : Bool) := if c then u.2.1 else u.1
def names (u : Labels) (d c : Bool) : Ids :=
  (lands u c,tab 0 (lands u c) (key u d))
def seats (u : Labels) (d : Bool) : Mix.Shelf := (names u d false,names u d true)
def frame (u : Labels) (v : Ramp.Rack.Span) :=
  Mix.union (Mix.union (seats u false) (unionAt v)) (seats u true)
def census (N : ℕ) (x : Cabinet F) (ξ : Mem ℕ) (code : Epoch.Codes) (M : ListAt) :=
  frame (labels N x ξ code) (M,0,extentCount x)

theorem get_seats (u : Labels) (c d : Bool) : Mix.get (seats u d) c = names u d c := by
  cases c <;> rfl

theorem available (h : Paint x s) (i : Fin N) (c : Bool) :
    Beam.want s c i ↔ i.val < lands (labels N x ξ code) c := by
  cases c
  · exact ⟨fun _ => i.isLt,fun _ => .inl rfl⟩
  simp [Beam.want,h i,TF.tone,lands,labels,i.isLt,lt_min_iff]

theorem seats_record (h : Paint x s) (Y : Fin N → Fin N → F) (d : Bool) :
    Mix.Records (seats (labels N x ξ code) d)
      (Vessel.fieldRows s (key (labels N x ξ code) d) Y) := by
  intro c j
  rw [Mix.member,get_seats]
  constructor
  · intro t
    obtain ⟨i,g,rfl⟩ := mem_image.mp t
    have v : i < lands (labels N x ξ code) c := mem_range.mp g
    have m : lands (labels N x ξ code) c ≤ N := by cases c;exact le_rfl;exact min_le_left _ _
    let a : Fin N := ⟨i,v.trans_le m⟩
    exact ⟨_,a,mem_univ _,(tab_in _ _ v).symm,(available h a c).mpr v,rfl⟩
  rintro ⟨_,i,_,rfl,e,_⟩
  have m := (available (ξ:=ξ) (code:=code) h i c).mp e
  exact mem_image.mpr ⟨_,mem_range.mpr m,tab_in _ _ m⟩

namespace Fits
variable (fit : Fits p s K R J S)
include fit
theorem lengths (c d : Bool) :
    (Mix.get (seats (labels N x ξ code) d) c).1 ≤ Cloth.width K R c := by
  rw [get_seats]
  cases c
  · exact fit.dim
  exact (min_le_right _ _).trans fit.size

theorem rate (c : Bool) : Cloth.width K R c ≤ K := by cases c;exact le_rfl;exact fit.cols

theorem minimum : 2 ≤ S := by
  have t := fit.space
  unfold fuel at t
  omega
end Fits

namespace Trunk
variable (m : Trunk p code.1 J t₀ A M) (fit : Fits p s code.1 R J S)
include m fit

theorem room (c : Bool) : (Mix.get (census N x ξ code M) c).1 + 2*Cloth.width code.1 R c ≤
    S*Cloth.width code.1 R c := by
  let u := labels N x ξ code
  let v := (M,0,extentCount x)
  have t := m.tally fit c
  have h := Ramp.Pocket.joined (Mix.union (seats u false) (unionAt v)) (seats u true) c
  have y := Ramp.Pocket.joined (seats u false) (unionAt v) c
  have e : (Mix.get (unionAt v) c).1 ≤ Mix.tally (batch (M,0,extentCount x) c) := by
    rw [get_eq];exact Mix.combine_le _
  have l : (Mix.get (seats u true) c).1 ≤ Cloth.width code.1 R c := fit.lengths _ _
  have w : (Mix.get (seats u false) c).1 ≤ Cloth.width code.1 R c := fit.lengths _ _
  exact Nat.add_le_add_right h _ |>.trans (by omega)

theorem indexed (g : Base p ξ code t₀) :
    Mix.Indexed (census N x ξ code M) (lot p code s ξ A Y) :=
  (((seats_record (ξ:=ξ) (code:=code) fit.dye (axis F) false).union m.records).union
    (seats_record (ξ:=ξ) (code:=code) fit.dye Y true)).indexed
    (g.consistent (fun r e _ => m.secure r e))

end Trunk

variable {ι : Type} {T : ι → ℝ} {w : ι → Labels × Ramp.Rack.Span}
theorem paid_frame (b : Budget T)
    (e : ∀ i c, ((lands (w i).1 c:ℕ):ℝ) ≤ T i)
    (f : ∀ i c, ((Mix.tally (batch (w i).2 c)):ℝ) ≤ T i)
    (g : ∀ i c, ((lands (w i).1 c + Mix.tally (batch (w i).2 c):ℕ):ℝ) ≤ T i) :
    Paid F w (fun i => frame (w i).1 (w i).2) T := by
  let P := Fixed.var (F:=F) (X:=Labels × Ramp.Rack.Span)
  have n (c d) : Paid F w (fun i => names (w i).1 d c) T := by
    have a : Fixed F (fun w : Labels × Ramp.Rack.Span => lands w.1 c) := by cases c <;> circuit
    exact (a.paid w b).pair
      (a.payTab (.num 0) (show Fixed F (fun u : (Labels × Ramp.Rack.Span) × ℕ =>
        key u.1.1 d u.2) by
          cases d
          · change Fixed F (fun u : (Labels × Ramp.Rack.Span) × ℕ => Epoch.raw u.1.1.2.2.2 u.2)
            circuit
          change Fixed F (fun u : (Labels × Ramp.Rack.Span) × ℕ => u.1.1.2.2.1 u.2)
          circuit) w b (fun i => e i c))
  have q (d) : Paid F w (fun i => seats (w i).1 d) T := (n false d).pair (n true d)
  have z := (P.snd.paid w b).seq (Ramp.Rack.paid (F:=F) (w:=fun i => (w i).2) b f)
  have p (i c d) : ((Mix.get (seats (w i).1 d) c).1:ℝ) ≤ T i := by
    rw [get_seats];exact e i c
  have s (i c) : ((Mix.get (unionAt (w i).2) c).1:ℝ) ≤ T i := by
    rw [get_eq];exact (Nat.cast_le.mpr (Mix.combine_le _)).trans (f i c)
  have l := ((q false).pair z).seq (Mix.union_paid b (s₁:=fun i => seats (w i).1 false)
    (s₂:=fun i => unionAt (w i).2) (fun i c => p i c false) s)
  refine (l.pair (q true)).seq (Mix.union_paid b
    (s₁:=fun i => Mix.union (seats (w i).1 false) (unionAt (w i).2))
    (s₂:=fun i => seats (w i).1 true) ?_ (fun i c => p i c true))
  intro i c
  apply le_trans _ (g i c)
  apply Nat.cast_le.mpr
  apply (Ramp.Pocket.joined ..).trans
  rw [get_eq,get_seats]
  exact Nat.add_le_add_left (Mix.combine_le _) _
end Flock
end NR15.Flag.Aux.Ridge
