import GMP.Near.Engine.Launch
import GMP.Near.Vista.Pack

/-!
# Uniform bounds on the near-regime tables and sparse address spaces

For the short regime, `uniform` bounds the three table lengths, their
generation costs and the header computation together by a constant times
the graph order. It also bounds every output field of each array, even
at addresses that no search can reach. The mixed-radix addresses and
their decoding are verified in both directions. `sentinel` bounds the
extra power of two used for ranks.

For the other regime, `directories` bounds the two geometric address
spans, and `local_storage` adds local tree and color spans and the three
backing cells for each sparse key. These are polynomial address bounds.
The constants precede the input order, the requested length and the batch.
-/

namespace GMP.Near.Audit

open GMP.Cost
open GMP.Queries.Digit (Bit)
open GMP.Reduction.ArrayCode (keep)

variable {c : ℕ} {d : Tiny.Shape}

/-! ## Aggregate cost and exact dimensions of the three short tables -/

def volume (s : ℕ) (d : Tiny.Shape) :=
  let l := Tiny.generate d
  let q := Short.tables (s,d.1)
  l.1.2.size + q.1.1.2.size + q.1.2.2.size + l.2 + q.2

theorem generators :
    Checked Bit (fun d => keep d (Tiny.generate d)) ∧
    Checked Bit (fun v => keep v (Short.tables v)) :=
  ⟨Tiny.checkedGenerate,Short.checkedTables⟩

theorem lengths (d : Tiny.Shape) (s i j : ℕ) :
    (Tiny.generate d).1.2.size + (Short.tables (s,d.1)).1.1.2.size +
      (Short.tables (s,d.1)).1.2.2.size ≤ Tiny.work d i + Short.universal s d.1 j := by
  obtain ⟨_,_,t⟩ := Tiny.generate_spec
  obtain ⟨_,_,q⟩ := Short.tables_spec
  rw [(t d).1.read.size,(q s d.1).1.chips.table.size,(q s d.1).1.rank.table.size,Nat.add_assoc]
  refine Nat.add_le_add ?_ ?_
  · exact (Tiny.capacity_le d).trans ((Nat.le_succ _).trans
      (Nat.le_mul_of_pos_left _ (pow_pos (Nat.succ_pos _) _)))
  exact (Nat.le_add_right _ 2).trans (Nat.le_mul_of_pos_left _ (pow_pos (Nat.succ_pos _) _))

theorem tables (a c : ℕ) : ∃ C, ∀ {n B : ℕ} {d : Tiny.Shape},
    0 < n → 0 < B → B^10000 ≤ Time.width n →
    d.1 ≤ a*Scale.period n B → d.2 ≤ c*B → volume (Scale.chip n) d ≤ C*n := by
  obtain ⟨R,i,t⟩ := Tiny.generate_spec
  obtain ⟨S,j,q⟩ := Short.tables_spec
  obtain ⟨L,u⟩ := Scale.estimates (Scale.constant a c) i j
  refine ⟨(1+R+S)*L,?_⟩
  intro n B d hn hb cut rows slots
  have size := u n d hn (Scale.radix_bound hn hb cut rows slots)
  have one := (lengths d (Scale.chip n) i j).trans size
  have x := (t d).2.trans (Nat.mul_le_mul_left R ((Nat.le_add_right _ _).trans size))
  have y := (q (Scale.chip n) d.1).2.trans (Nat.mul_le_mul_left S ((Nat.le_add_left _ _).trans size))
  rw [Nat.mul_assoc,Nat.add_mul,Nat.add_mul,Nat.one_mul]
  exact Nat.add_le_add (Nat.add_le_add one x) y

theorem selected (f : Bool) (c : ℕ) :
    ∃ C, ∀ {x : Engine.Batch 4} {d : ℕ}, Engine.Fits x c d → x.tiny = true →
      ∀ {E : Type} (e : E),
      let z := Engine.shortPlan 4 f (Engine.header (x.input e))
      z.2 + volume z.1.1 z.1.2 ≤ C*x.n := by
  obtain ⟨H,test⟩ := tables (Partition.smallFactor f 4) c
  refine ⟨32+H,?_⟩
  intro x d fits tiny E e
  obtain ⟨eq,cost⟩ := Engine.shortPlan_spec f x e fits.positive
  have cut : x.b^10000 ≤ Time.width x.n := of_decide_eq_true tiny
  have rows : (x.shape f).1 ≤ Partition.smallFactor f 4*Scale.period x.n x.b := by
    change Partition.smallFactor f 4*x.s.1.2.2.2 ≤ _
    rw [fits.scale.stride]
    exact le_rfl
  have aux := test (d := x.shape f) fits.positive x.pos cut rows fits.room
  dsimp only
  rw [eq,Nat.add_mul]
  exact Nat.add_le_add ((Nat.le_succ _).trans cost) aux

theorem sentinel (c : ℕ) :
    ∃ A, ∀ {x : Engine.Batch 4} {d : ℕ}, Engine.Fits x c d →
      2^(Scale.chip x.n * (8*c)) ≤ A*x.n^c := by
  refine ⟨(4*256)^c,?_⟩
  intro x d fits
  have small : Scale.chip x.n * 8 ≤ Time.width x.n+8 := by
    unfold Scale.chip
    omega
  rw [← Nat.mul_assoc,pow_mul,← mul_pow]
  apply Nat.pow_le_pow_left
  refine (Nat.pow_le_pow_right (by decide) small).trans ?_
  rw [pow_add,Nat.mul_right_comm 4 256 x.n]
  exact Nat.mul_le_mul_right _ (Scale.top fits.positive)

/-! ## Range of every address, including precomputed rows that have no semantic client -/

section Packets

open Tiny

private theorem step (a k : ℕ) : a/k*k + a%k = a := by
  rw [Nat.mul_comm, Nat.div_add_mod]

theorem exhaustive {i : ℕ} (h : i < capacity (header d)) :
    Fits d (Tiny.decode (header d) i) ∧ address (header d) (Tiny.decode (header d) i) = i := by
  have hr : 0 < radix d := Tiny.pos d
  have hb : 0 < Tiny.bounds d := pow_pos hr _
  have ht : 0 < tests d := pow_pos hr _
  have hm : 0 < bitmap d := pow_pos (by decide) _
  refine ⟨⟨?_, Nat.mod_lt _ hb, Nat.mod_lt _ ht, Nat.mod_lt _ hm, Nat.mod_lt _ hm,
    Nat.mod_lt _ hr⟩,?_⟩
  · exact (Nat.div_lt_iff_lt_mul hb).2 ((Nat.div_lt_iff_lt_mul ht).2
      ((Nat.div_lt_iff_lt_mul hm).2 ((Nat.div_lt_iff_lt_mul hm).2
        ((Nat.div_lt_iff_lt_mul hr).2 h))))
  simp only [Tiny.decode,address,step]

def Complete (n : ℕ) (d : Shape) : Prop :=
  capacity (header d) ≤ n ∧
  (∀ i, i < capacity (header d) →
    Fits d (Tiny.decode (header d) i) ∧ address (header d) (Tiny.decode (header d) i) = i) ∧
  ∀ q, Fits d q → address (header d) q < n ∧ Tiny.decode (header d) (address (header d) q) = q

/-! ## Bounds on actual fields of all transition table entries -/

private theorem capacityLarge :
    radix d ≤ capacity (header d) ∧ rows d ≤ capacity (header d) := by
  have hr := Tiny.pos d
  have h₀ : 0 < rows d := pow_pos hr _
  have h₁ : 0 < Tiny.bounds d := pow_pos hr _
  have h₂ : 0 < tests d := pow_pos hr _
  have h₃ : 0 < bitmap d := pow_pos (by decide) _
  constructor
  · exact Nat.le_mul_of_pos_left _ (Nat.mul_pos (Nat.mul_pos
      (Nat.mul_pos (Nat.mul_pos h₀ h₁) h₂) h₃) h₃)
  exact (Nat.le_mul_of_pos_right _ h₁).trans ((Nat.le_mul_of_pos_right _ h₂).trans
    ((Nat.le_mul_of_pos_right _ h₃).trans ((Nat.le_mul_of_pos_right _ h₃).trans
      (Nat.le_mul_of_pos_right _ hr))))

private theorem hit (x : Tiny.Probe) :
    (Tiny.find x).1 ≤ x.1.1 ∧ (Tiny.find x).2 < radix x.1 := by
  unfold Tiny.find
  apply Micro.sweep_spec (fun i (t : Tiny.Hit) => t.1 ≤ i ∧ t.2 < radix x.1)
  · exact ⟨le_rfl,Tiny.pos _⟩
  intro i hi t ht
  unfold Tiny.attempt
  split
  · exact ⟨le_rfl,Tiny.component_lt _ _ _ _⟩
  exact ⟨ht.1.trans (Nat.le_succ _),ht.2⟩

def Within (N : ℕ) (v : Tiny.Reply) :=
  v.1 < N ∧ v.2.1 < N ∧ v.2.2.1 < N ∧ v.2.2.2 < N

theorem reply_bound {q : Tiny.Packet} (h : Tiny.Fits d q) :
    Within (capacity (header d)) (Tiny.reply (d,q)) := by
  let x : Tiny.Edit := ((d,q),Tiny.find (d,q))
  obtain ⟨hy,hv⟩ := hit (d,q)
  have hy' : x.2.1 < radix d := hy.trans_lt (show d.1 < radix d by unfold radix; omega)
  exact ⟨hy'.trans_le capacityLarge.1,
    (Tiny.rewrite_spec (x := x) false h.exclusion hv).width.trans_le capacityLarge.2,
    (Tiny.rewrite_spec (x := x) true h.exclusion hv).width.trans_le capacityLarge.2,
    (Tiny.next_lt h.exclusion hv).trans_le capacityLarge.1⟩

theorem array_bound {N : ℕ} (h : Complete N d) :
    let r := (Tiny.generate d).1.2
    ∀ i, i < r.size → Within N (r[i]?.getD Tiny.blank) := by
  obtain ⟨_,_,ht⟩ := Tiny.generate_spec
  have hd := (ht d).1.read
  dsimp only
  intro i hi
  rw [hd.size] at hi
  rw [hd.read Tiny.blank i hi]
  obtain ⟨a,b,c,e⟩ := reply_bound (h.2.1 i hi).1
  exact ⟨a.trans_le h.1,b.trans_le h.1,c.trans_le h.1,e.trans_le h.1⟩

end Packets

/-! ## Fields of every chip and predecessor entry -/

section Pieces

open Micro

private theorem chip_fields (x y s : ℕ) :
    let c := Micro.result s x y
    c.1.1 < span s ∧ c.1.2 ≤ span s ∧ c.2 < span s := by
  have h : 2^s ≤ span s := Nat.le_mul_of_pos_right _ (two_pos s)
  refine ⟨(short_lt s x y).trans_le ((radix_le s x).trans h),?_,(peak_lt s x y).trans_le h⟩
  exact (pack_radix s x y).le.trans ((radix_le s x).trans h)

private theorem answer (z : Guide.Address) : Guide.test z ≤ z.1.1 := by
  have h : Guide.count z ≤ z.1.1 := Nat.le_of_lt_succ (Nat.mod_lt _ (Nat.succ_pos _))
  refine le_trans ?_ h
  unfold Guide.test tally
  apply sweep_spec (fun i (u : ℕ) => u ≤ i)
  · exact le_rfl
  intro i _ u hu
  split
  · exact le_rfl
  exact hu.trans (Nat.le_succ _)

def ChipsBound (N : ℕ) (c : Pred.Catalog) :=
  (∀ i, i < c.1.2.size →
    let v := c.1.2[i]?.getD Micro.start
    v.1.1 < N ∧ v.1.2 ≤ N ∧ v.2 < N) ∧
   ∀ i, i < c.2.2.size → c.2.2[i]?.getD 0 < N

theorem small_bound (s : ℕ) {N : ℕ} (h : volume s d ≤ N) :
    ChipsBound N (Short.tables (s,d.1)).1 := by
  obtain ⟨_,_,ht⟩ := Short.tables_spec
  have c := (ht s d.1).1.chips.table
  have p := (ht s d.1).1.rank.table
  dsimp only [volume] at h
  rw [c.size,p.size] at h
  have hs : span s ≤ N := by omega
  have hp : Guide.capacity (Guide.header d.1) ≤ N := by omega
  constructor
  · intro i hi
    rw [c.size] at hi
    rw [c.read Micro.start _ hi]
    obtain ⟨u,v,w⟩ := chip_fields (i/Micro.base s) (i%Micro.base s) s
    exact ⟨u.trans_le hs,v.trans hs,w.trans_le hs⟩
  intro i hi
  rw [p.size] at hi
  rw [p.read 0 _ hi]
  have hb : 0 < 2^(d.1+1) := two_pos _
  exact (answer (Guide.header d.1,i)).trans_lt ((Nat.lt_succ_self _).trans_le
    ((Nat.le_mul_of_pos_right _ (pow_pos hb d.1)).trans
      ((Nat.le_mul_of_pos_right _ hb).trans hp)))

end Pieces

/-! ## All short table lengths, construction costs, cell fields and packed addresses -/

def Uniform (N : ℕ) (z : Run (ℕ × Tiny.Shape)) : Prop :=
  z.2 + volume z.1.1 z.1.2 ≤ N ∧ Complete N z.1.2 ∧
  (let r := (Tiny.generate z.1.2).1.2
   ∀ i, i < r.size → Within N (r[i]?.getD Tiny.blank)) ∧
  ChipsBound N (Short.tables (z.1.1,z.1.2.1)).1

theorem uniform (f : Bool) (c : ℕ) :
    ∃ C, ∀ {x : Engine.Batch 4} {d : ℕ}, Engine.Fits x c d → x.tiny = true →
      ∀ {E : Type} (e : E), Uniform (C*x.n) (Engine.shortPlan 4 f (Engine.header (x.input e))) := by
  obtain ⟨C,hc⟩ := selected f c
  obtain ⟨_,_,ht⟩ := Tiny.generate_spec
  refine ⟨C,?_⟩
  intro x d fits flag E e
  let z := Engine.shortPlan 4 f (Engine.header (x.input e))
  have h : z.2 + volume z.1.1 z.1.2 ≤ C*x.n := hc fits flag e
  have hv : volume z.1.1 z.1.2 ≤ C*x.n := (Nat.le_add_left _ _).trans h
  have sz : Tiny.capacity (Tiny.header z.1.2) ≤ C*x.n := by
    rw [← (ht z.1.2).1.read.size]
    dsimp only [volume] at hv
    omega
  have all : Complete (C*x.n) z.1.2 :=
    ⟨sz,fun _ h => exhaustive h,fun _ h => ⟨h.encode.1.trans_le sz,h.encode.2⟩⟩
  exact ⟨h,all,array_bound all,small_bound _ hv⟩

/-! ## Address sizes for both sparse geometric dictionaries -/

open GMP.Near.Micro (Poly)

abbrev Valid (c : ℕ) := {x : Engine.Batch 4 // ∃ d, Engine.Fits x c d}

def order (x : Valid c) := x.val.n

theorem size_poly (c : ℕ) :
    Poly (order (c := c)) (fun x => x.val.b) := by
  apply ((Poly.param _).plus 2).mono
  intro x
  exact Nat.add_le_add_right (Nat.div_le_self _ _) 2

theorem jump_poly (c : ℕ) :
    Poly (order (c := c)) (fun x => Scale.jump x.val.n) := by
  apply ((Poly.const _ (2^34)).mul (Poly.param _)).mono
  intro x
  obtain ⟨_,fit⟩ := x.property
  exact (Nat.le_self_pow (by decide : (32:ℕ) ≠ 0) _).trans ((Scale.jump_le fit.positive).trans
    (Nat.mul_le_mul_left _ (Outer.width_le _)))

theorem grid_poly (c : ℕ) (f : Bool) :
    Poly (order (c := c)) (fun x => x.val.longPlan f) := by
  have h := ((size_poly c).power 120).mul ((jump_poly c).power 4)
  have cuts : Poly (order (c := c)) (fun x => x.val.cuts) := by
    apply ((Poly.const _ c).mul (size_poly c)).mono
    intro x
    obtain ⟨_,fit⟩ := x.property
    exact fit.room
  apply (((Poly.const _ (Partition.smallFactor f 4)).mul h).add cuts).mono
  intro x
  obtain ⟨_,fit⟩ := x.property
  rw [Engine.Batch.longPlan,Catalog.extent,fit.scale.stride]
  exact le_rfl

def reserve (k m : ℕ) :=
  let d := Owners.dimension k (Owners.shape m)
  d.slots + d.capacity

theorem reserve_poly {X : Type} {w r : X → ℕ} (p : Poly w r) (k : ℕ) :
    Poly w (fun x => reserve k (r x)) := by
  have card : Poly w (fun x => 2^Time.width (r x)) := by
    apply (((Poly.const _ 4).mul p).plus 1).mono
    intro x
    rcases Nat.eq_zero_or_pos (r x) with z|nz
    · rw [z]
      decide
    exact (Scale.top nz).trans (Nat.le_succ _)
  have h := ((p.mono (u := fun x => Time.width (r x)) (fun _ => Outer.width_le _)).plus 3).times 10
  have space : Poly w (fun x => 2^((Time.width (r x)+3)*10)) := by
    apply ((card.times 8).power 10).mono
    intro x
    rw [pow_mul,pow_add]
    exact le_rfl
  have lists := (h.plus 2).power k
  have boxes := (((Poly.const _ 2).mul space).plus 2).power k
  have slots := ((h.plus 1).times k).mul space
  have rows := (((h.plus 1).mul space).mul lists).mul boxes
  exact slots.add (rows.mul (space.plus 1))

#guard Filter.edgeSize = 68
#guard Vista.channels = 133
#guard Filter.repSize Vista.channels = 167

theorem directories (c : ℕ) (f : Bool) : ∃ A t, ∀ {x : Engine.Batch 4} {d},
    Engine.Fits x c d → ∀ {E : Type} (e : E),
    let z := Engine.longPlan 4 f (Engine.header (x.input e))
    reserve Filter.edgeSize z.1 + reserve (Filter.repSize Vista.channels) z.1 ≤ A*(x.n+1)^t := by
  have p := grid_poly c f
  obtain ⟨A,t,bound⟩ := (reserve_poly p Filter.edgeSize).add
    (reserve_poly p (Filter.repSize Vista.channels))
  refine ⟨A,t,?_⟩
  intro x d fits E e
  dsimp only
  rw [(Engine.longPlan_spec f x e fits.positive).1]
  exact bound ⟨x,⟨d,fits⟩⟩

/-! ## Logical address space of every sparse table in a local list -/

def localCapacity (v : Cell.Shape) (r : ℕ) :=
  Cell.axisSize v + 2*Cell.count v + 2*r + Color.slots r

def backing (m r : ℕ) :=
  3 * (reserve Filter.edgeSize m + reserve (Filter.repSize Vista.channels) m +
    reserve 0 m + localCapacity (Owners.shape m) r)

theorem backing_poly {X : Type} {w r : X → ℕ} (p : Poly w r) :
    Poly w (fun x => backing (r x) (Owners.shape (r x)).2) := by
  have card : Poly w (fun x => (Owners.shape (r x)).2) := by
    apply (((Poly.const _ 4).mul p).plus 1).mono
    intro x
    change 2^Time.width (r x) ≤ _
    rcases Nat.eq_zero_or_pos (r x) with z|nz
    · rw [z]
      decide
    exact (Scale.top nz).trans (Nat.le_succ _)
  have axis := ((p.mono (u := fun x => Time.width (r x)) (fun _ => Outer.width_le _)).plus 1).mul card
  have n := (axis.mul axis).mul axis |>.mul axis |>.mul axis
  have twice := Poly.const w 2
  have colors := (card.plus 1).mul (card.plus 1)
  have budget := ((axis.add (twice.mul n)).add (twice.mul card)).add colors
  have sources := (reserve_poly p Filter.edgeSize).add (reserve_poly p (Filter.repSize Vista.channels))
  exact (Poly.const _ 3).mul ((sources.add (reserve_poly p 0)).add budget)

theorem local_storage (c : ℕ) (f : Bool) : ∃ A t, ∀ {x : Engine.Batch 4} {d}, Engine.Fits x c d →
    ∀ {E : Type} (e : E), let z := Engine.longPlan 4 f (Engine.header (x.input e))
    ∀ u : Cell.Chart, Cell.Proper u → u.1 = Owners.shape z.1 →
      backing z.1 (Cell.length u) ≤ A*(x.n+1)^t := by
  obtain ⟨A,t,h⟩ := backing_poly (grid_poly c f)
  refine ⟨A,t,?_⟩
  intro x d fits E e
  dsimp only
  rw [(Engine.longPlan_spec f x e fits.positive).1]
  intro u ok eq
  refine le_trans ?_ (h ⟨x,⟨d,fits⟩⟩)
  have len := ok.room
  rw [eq] at len
  apply Nat.mul_le_mul_left
  apply Nat.add_le_add_left
  exact Nat.add_le_add (Nat.add_le_add_left (Nat.mul_le_mul_left _ len) _)
    (Nat.mul_le_mul (Nat.succ_le_succ len) (Nat.succ_le_succ len))

end GMP.Near.Audit
