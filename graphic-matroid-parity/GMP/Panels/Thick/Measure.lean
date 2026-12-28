import GMP.Panels.Thick.Index
import GMP.Panels.Thick.Digits

/-!
# The cofactor and mixed products as endpoint counts

A row of the change log contributes two old endpoints to the cofactor
table, and all four old/current pairs of endpoints to the mixed table.
Reversing the order on one side gives strict prefix tests in both
directions. The band records the shell and the old side.
-/

namespace GMP.Panels.Thick.Measure

open GMP.Panels.FrozenChart

open GMP.Graphic GMP.Search GMP.Search.Ordered.Input GMP.Search.Names
open GMP.Panels.Commit GMP.Trail GMP.Shell.Meta GMP.Refresh
open UMP.HI UMP.HI.Config UMP.HI.Reverse Finset
open scoped Classical Matrix symmDiff

variable {n m k i j d : ℕ} {G : Instance (Fin n) (Fin m)}
  {s : UMP.Selection m} {t : State (Node n m) Bit} {a : Frozen.Archive}
  {h : FrozenChart G s t k a} {B D : h.Bag} {x y z : Node n m}
  {C E : SignalSpace n m} {r w : Row n m} {Z : Positions (Row n m)}
  {L : Library} {c c₁ c₂ : h.Terminal} {J K : h.Peak} {g : h.Group}
  {p : h.Loose} {q : Option (Node n m)} {u : h.Draft}
  {rot rank : ℕ → ℕ}

open GMP.Plugs GMP.Cost GMP.Refresh GMP.Rays GMP.Reduction.ArrayCode GMP.Queries
open GMP.Near.Fixed

variable {O : Node n m → Option (Node n m)} {v v₁ v₂ u₁ u₂ : Node n m}
  {b : Bool} {ls : List (Node n m × Node n m)} {S : Plugs.Store}
variable {W E₀ : Type} {ask : Shelf.Get W} {reader : E₀ → Digit} {w₀ : W} {e₀ : E₀}
  {P : Tour.Points} {T : h.Itinerary} {ℓ : Tracks.Ledger G} {p₀ c₀ d₀ : ℕ}
  {e f : h.Badge} {Q : UMP.Selection m}
attribute [local irreducible] FrozenChart.pack FrozenChart.charts

open GMP.Panels.Thick.Offering GMP.Panels.FrozenChart.Scene.Day GMP.Queries.Tracks
variable {A : Axis.Tape} {r₀ s₀ : ℕ} {u₀ v₀ : h.Tile} {q₀ : Delta.Room W}

open GMP.Panels.Thick.Census
variable {F : Offering.Roll} {N : ℕ} {κ : Entry → ℕ} {v : Entry}
   {busy : 0 < B.count (.inl J)} {u₁ : ℕ}

open GMP.Panels.Thick.Navigation
variable {α β : Ticket} {ρ σ : ℕ → ℕ} {δ : Bool} {C₀ : Couple} {a₀ : Stamp}


def Small (N : ℕ) (a : Stamp) := a.2.1 < N ∧ a.2.2 < N
def Old (A : Array Tree.Row) (j : ℕ) := Rays.label A j
def New (A : Array Tree.Row) (j : ℕ) : Ticket := (!(Tree.row A j).1,j)

theorem marks {active : ℕ → Bool} (day : Tour.Realizes G active rot rank)
    (tag : Rays.Allowed n m α) : Small (span n m) (imprint rank n α) := by
  obtain ⟨l,r⟩ := Rays.bounds tag
  obtain ⟨_,R⟩ := day.ordered.order
  exact ⟨(R.perm.forward _ l).trans (by have := span_room n m; omega),
    (R.perm.forward _ r).trans (by have := span_room n m; omega)⟩

theorem zero_day (h : FrozenChart G s t k a) : h.emptyBag.activeAt = onTree s h.roots := by
  simp [Bag.activeAt,Bag.free,h.empty_proposal,h.empty_spent]

theorem origin (h : FrozenChart G s t k a) : h.emptyBag.current = h.K0 := by
  have eq₁ : s ∆ h.emptyBag.proposal = s := by simp [h.empty_proposal]
  have eq₂ : h.emptyBag.free = h.roots := by simp [Bag.free,h.empty_spent]
  have same {d : UMP.Selection m} {q : Finset (Fin n)}
      (b : UMP.Augment.Completed G.matrix d q) (e : d = s) (z : q = h.roots) :
      panel G h.roots b = h.K0 := by
    subst d q
    exact (Refresh.initial_eq h.initial).symm
  exact same h.emptyBag.exchange.complete eq₁ eq₂

theorem old_label (g : Ground h.roots x) : h.emptyBag.Labels (Old a.rows (num x)) := by
  refine ⟨.inr ⟨x,rfl,g,?_⟩⟩
  change h.emptyBag.basisFlag x = (Tree.row a.rows (num x)).1
  rw [Bag.chart_side (h := h) h.chart]
  simp [Bag.basisFlag,Bag.free,h.empty_proposal,h.empty_spent]

theorem new_label (u : x ∈ B.U) : B.Labels (New a.rows (num x)) := by
  refine ⟨.inr ⟨x,rfl,B.U_ground u,?_⟩⟩
  change B.basisFlag x = !(Tree.row a.rows (num x)).1
  rw [Bag.chart_side (h := h) h.chart]
  have nz := (B.swap_iff x).mp u
  cases hx : B.basisFlag x <;> cases hy : Refresh.chosen s h.roots x <;> simp_all

end GMP.Panels.Thick.Measure

namespace GMP.Panels.Thick.Measure

open GMP.Near GMP.Cost GMP.Near.Micro GMP.Near.Fixed GMP.Near.Geo GMP.Queries.Digit
open GMP.Reduction.ArrayCode Finset
variable {X Y Z S : Type} {w m n : X → ℕ} {f : X → Y} {g : X → Z}
  {c : X → Ancestry.Charts} {T : X → Sparse} {H u v : X → ℕ} {test : X → ℕ → Bool}

open GMP.Panels.Thick.Navigation
open GMP.Panels.Thick.Offering
open GMP.Panels.Thick.Census
variable {A : Offering.Roll} {N : ℕ} {κ : Entry → ℕ}

open GMP.Rays
variable {a b c d : Rays.Stamp} {x y z : ℕ} {i j : Bool} {s : Sparse}


def band (o : ℕ) (b : Bool) := 2*o + b.toNat
def tip (a : Rays.Stamp) (i : Bool) := if i then a.2.2 else a.2.1
def slot (N : ℕ) (b : Bool) (x : ℕ) := if b then x else N-1-x
def here (N : ℕ) (a : Rays.Stamp) (i : Bool) := slot N a.1 (tip a i)
def there (N : ℕ) (a : Rays.Stamp) (i : Bool) := slot N (!a.1) (tip a i)
def probe (N : ℕ) (a b : Rays.Stamp) (i j : Bool) : Bit :=
  if b.1 = (!a.1) ∧ here N b j < there N a i then 1 else 0
def parity (j : ℕ) : Bit := if j%2=0 then 0 else 1
def weight (r : Bit) : ℕ := if r=0 then 0 else 1

theorem band_lt (h : 2*x+1 < N) (i : Bool) : band x i < N := by
  unfold band
  cases i <;> simp <;> omega

theorem band_inj : band x i = band y j ↔ x = y ∧ i = j := by
  cases i <;> cases j <;> simp [band] <;> omega

theorem Small.tip (a₀ : Small N a) (i : Bool) : tip a i < N := by
  cases i
  · exact a₀.1
  exact a₀.2

theorem Small.here (a₀ : Small N a) (i : Bool) : here N a i < N := by
  have := a₀.tip i
  unfold Measure.here slot
  split <;> omega

theorem Small.there (a₀ : Small N a) (i : Bool) : there N a i < N := by
  have := a₀.tip i
  unfold Measure.there slot
  split <;> omega

theorem probe_eq (a₀ : Small N a) (b₀ : Small N b) (i j : Bool) :
    probe N a b i j = if a.1 then (if b.1 then 0 else Tour.cmp false (tip a i) (tip b j))
      else if b.1 then Tour.cmp false (tip b j) (tip a i) else 0 := by
  have := a₀.tip i
  have := b₀.tip j
  cases e : a.1 <;> cases f : b.1 <;> simp [probe,here,there,slot,e,f,Tour.cmp]
  congr 1; exact propext (by omega)

theorem probes (a₀ : Small N a) (b₀ : Small N b) :
    ∑ i, ∑ j, probe N a b i j = Rays.contact (a,b) := by
  simp only [Fintype.sum_bool,probe_eq a₀ b₀]
  cases e : a.1 <;> cases f : b.1 <;>
    simp only [Rays.contact,Rays.crossing,tip,e,f,ite_false,ite_true,Bool.false_eq_true,
      add_zero] <;> ac_rfl

theorem weight_eq (r : Bit) : (weight r : Bit) = r := by
  have h : ∀ r : Bit, (weight r : Bit) = r := by decide
  exact h r

theorem parity_eq (z : ℕ) : parity z = (z : Bit) := by
  have h : (z : Bit).val = z%2 := ZMod.val_natCast _ _
  rw [← ZMod.natCast_zmod_val (z : Bit),h]
  rcases Nat.mod_two_eq_zero_or_one z with f|f <;> simp [parity,f]

end GMP.Panels.Thick.Measure

namespace GMP.Panels.Thick.Measure

open GMP.Near GMP.Cost GMP.Near.Micro GMP.Near.Fixed GMP.Near.Geo GMP.Queries.Digit
open GMP.Reduction.ArrayCode Finset
variable {X Y Z S : Type} {w m n : X → ℕ} {f : X → Y} {g : X → Z}
  {c : X → Ancestry.Charts} {T : X → Sparse} {H u v : X → ℕ} {test : X → ℕ → Bool}

open GMP.Panels.Thick.Navigation
open GMP.Panels.Thick.Offering
open GMP.Panels.Thick.Census
variable {A : Offering.Roll} {N : ℕ} {κ : Entry → ℕ}

open GMP.Rays
variable {a b c d : Rays.Stamp} {x y z : ℕ} {i j : Bool} {s : Sparse}


/-- The first coordinate table may have variable radix. -/
abbrev Dial := ℕ × ℕ × ℕ × ℕ
abbrev Sample := ℕ × Bit × Rays.Stamp × Rays.Stamp
abbrev Scan := Sparse × Sparse

def scale (p : Dial) := p.1
def depthD (p : Dial) := p.2.1
def slices (p : Dial) := p.2.2.1
def level (p : Dial) := p.2.2.2

structure Legal (p : Dial) : Prop where
  grid : scale p ≤ 2 ^ depthD p
  high : scale p ≤ level p ^ slices p
  pos : 0 < level p

structure Good (N : ℕ) (u : Sample) : Prop where
  key : 2*u.1+1 < N
  first : Small N u.2.2.1
  last : Small N u.2.2.2
  flip : u.2.2.2.1 = (!u.2.2.1.1)

variable {p : Dial} {u : Sample} {o : ℕ}

def charge (p : Dial) (u : Sample) (j : Bool) :=
  Digits.insert false (slices p) (level p) (scale p) (band u.1 u.2.2.1.1)
    (here (scale p) u.2.2.1 j) (weight u.2.1)
def tick (p : Dial) (o : ℕ) (a : Rays.Stamp) (i : Bool) (s : Sparse) :=
  parity (Digits.query false (slices p) (level p) (scale p) (band o (!a.1))
    (there (scale p) a i) s)
def paint (p : Dial) (u : Sample) (s : Sparse) := charge p u true (charge p u false s)
def look (p : Dial) (o : ℕ) (a : Rays.Stamp) (s : Sparse) :=
  Rays.plus (tick p o a true s,tick p o a false s)

@[simp] theorem charge_size (p : Dial) (u : Sample) (j : Bool) (s : Sparse) :
    (charge p u j s).size = s.size := Digits.insert_size _ _ _ _ _ _ _ _
@[simp] theorem paint_size (p : Dial) (u : Sample) (s : Sparse) :
    (paint p u s).size = s.size := by simp [paint]

theorem hit (p : Dial) (o : ℕ) (a : Rays.Stamp) (u : Sample) (i j : Bool) :
    (if band u.1 u.2.2.1.1 = band o (!a.1) ∧
      here (scale p) u.2.2.1 j < there (scale p) a i then u.2.1 else 0) =
    if u.1 = o then probe (scale p) a u.2.2.1 i j * u.2.1 else 0 := by
  simp only [band_inj]
  by_cases k : u.1 = o <;> by_cases b : u.2.2.1.1 = (!a.1) <;>
    simp [k,b,probe,ite_mul]

theorem tick_one (laws : Legal p) (pay : Good (scale p) u)
    (mem : Digits.space (slices p) (level p) (scale p) ≤ s.size)
    (k : 2*o+1 < scale p) (a₀ : Small (scale p) a) (i j : Bool) :
    tick p o a i (charge p u j s) = tick p o a i s +
      (if u.1 = o then probe (scale p) a u.2.2.1 i j * u.2.1 else 0) := by
  rw [tick,charge,Digits.query_insert false mem laws.pos (band_lt pay.key _)
    (pay.first.here _) (band_lt k _) (a₀.there i) laws.high]
  simp only [Digits.join,Bool.false_eq_true,ite_false,parity_eq,tick,
    Nat.cast_add,Nat.cast_ite,Nat.cast_zero,weight_eq,hit]

theorem look_one (laws : Legal p) (pay : Good (scale p) u)
    (mem : Digits.space (slices p) (level p) (scale p) ≤ s.size)
    (k : 2*o+1 < scale p) (a₀ : Small (scale p) a) :
    look p o a (paint p u s) = look p o a s +
      (if u.1 = o then Rays.contact (a,u.2.2.1) * u.2.1 else 0) := by
  have f := tick_one laws pay mem k a₀
  have e := tick_one (s := charge p u false s) laws pay (by rwa [charge_size]) k a₀
  simp only [look,paint,Rays.plus,e,f,← probes a₀ pay.first,Fintype.sum_bool,add_mul]
  by_cases k : u.1 = o <;> simp only [k,ite_true,ite_false,add_zero]
  ac_rfl

end GMP.Panels.Thick.Measure

namespace GMP.Panels.Thick.Measure

open GMP.Near GMP.Cost GMP.Near.Micro GMP.Near.Fixed GMP.Near.Geo GMP.Queries.Digit
open GMP.Reduction.ArrayCode Finset
variable {X Y Z S : Type} {w m n : X → ℕ} {f : X → Y} {g : X → Z}
  {c : X → Ancestry.Charts} {T : X → Sparse} {H u v : X → ℕ} {test : X → ℕ → Bool}

open GMP.Panels.Thick.Navigation


variable {N : ℕ}

open GMP.Rays
variable {a b c d : Rays.Stamp} {x y z : ℕ} {i j : Bool} {s : Sparse}
variable {p : Dial} {u : Sample} {o : ℕ} {A : Array Sample} {L : List Sample}


def trace (p : Dial) (u : Sample) (i j : Bool) :=
  Grid.insert (depthD p) (scale p) (band u.1 u.2.2.1.1)
    (here (scale p) u.2.2.1 i) (here (scale p) u.2.2.2 j)
def gate (a b : Rays.Stamp) (r : Bit) := if b.1 = (!a.1) then r else 0
def sweep (p : Dial) (o : ℕ) (a b : Rays.Stamp) (i j : Bool) (s : Sparse) :=
  gate a b (parity (Grid.query (depthD p) (scale p) (band o (!a.1))
    (there (scale p) a i) (there (scale p) b j) s))
def tint (p : Dial) (u : Sample) (s : Sparse) :=
  trace p u true true (trace p u true false (trace p u false true (trace p u false false s)))
def spot (p : Dial) (o : ℕ) (a b : Rays.Stamp) (s : Sparse) :=
  Rays.total ((sweep p o a b true true s,sweep p o a b true false s),
    sweep p o a b false true s,sweep p o a b false false s)

@[simp] theorem trace_size (p : Dial) (u : Sample) (i j : Bool) (s : Sparse) :
    (trace p u i j s).size = s.size := Grid.insert_size _ _ _ _ _ _
@[simp] theorem tint_size (p : Dial) (u : Sample) (s : Sparse) :
    (tint p u s).size = s.size := by simp [tint]

theorem gate_add (a b : Rays.Stamp) (r s : Bit) :
    gate a b (r+s) = gate a b r + gate a b s := by unfold gate; split <;> simp

theorem pair_hit (p : Dial) (a b : Rays.Stamp) (pay : Good (scale p) u)
    (o : ℕ) (i j r t : Bool) :
    gate a b (if band u.1 u.2.2.1.1 = band o (!a.1) ∧
        here (scale p) u.2.2.1 r < there (scale p) a i ∧
        here (scale p) u.2.2.2 t < there (scale p) b j then 1 else 0) =
      if u.1 = o then probe (scale p) a u.2.2.1 i r *
        probe (scale p) b u.2.2.2 j t else 0 := by
  simp only [probe,gate,band_inj,pay.flip]
  by_cases k : u.1 = o
  · by_cases h : u.2.2.1.1 = (!a.1)
    · by_cases f : b.1 = (!a.1)
      · simp [k,h,f,mul_ite,ite_and]
        split_ifs <;> rfl
      have f' : a.1 ≠ (!b.1) := fun eq => f (by rw [eq,Bool.not_not])
      simp [k,h,f',f]
    simp [k,h]
  simp [k]

theorem sweep_one (laws : Legal p) (pay : Good (scale p) u)
    (mem : Grid.space (depthD p) (scale p) ≤ s.size)
    (k : 2*o+1 < scale p) (a₀ : Small (scale p) a) (b₀ : Small (scale p) b)
    (i j r t : Bool) :
    sweep p o a b i j (trace p u r t s) = sweep p o a b i j s +
      (if u.1 = o then probe (scale p) a u.2.2.1 i r *
        probe (scale p) b u.2.2.2 j t else 0) := by
  rw [sweep,trace,Grid.query_insert mem
    ⟨band_lt pay.key _,pay.first.here _,pay.last.here _⟩
    ⟨band_lt k _,a₀.there _,b₀.there _⟩ laws.grid]
  simp only [sweep,parity_eq,Nat.cast_add,Nat.cast_ite,Nat.cast_one,Nat.cast_zero,
    gate_add,pair_hit p a b pay]

end GMP.Panels.Thick.Measure

namespace GMP.Panels.Thick.Measure

open GMP.Near GMP.Cost GMP.Near.Micro GMP.Near.Fixed GMP.Near.Geo GMP.Queries.Digit
open GMP.Reduction.ArrayCode Finset
variable {X Y Z S : Type} {w m n : X → ℕ} {f : X → Y} {g : X → Z}
  {c : X → Ancestry.Charts} {T : X → Sparse} {H u v : X → ℕ} {test : X → ℕ → Bool}

open GMP.Panels.Thick.Navigation


variable {N : ℕ}

open GMP.Rays
variable {a b c d : Rays.Stamp} {x y z : ℕ} {i j : Bool} {s : Sparse}
variable {p : Dial} {u : Sample} {o : ℕ} {A : Array Sample} {L : List Sample}


theorem sweep_tint (laws : Legal p) (pay : Good (scale p) u)
    (mem : Grid.space (depthD p) (scale p) ≤ s.size)
    (k : 2*o+1 < scale p) (a₀ : Small (scale p) a) (b₀ : Small (scale p) b)
    (i j : Bool) :
    sweep p o a b i j (tint p u s) = sweep p o a b i j s +
      (if u.1 = o then (∑ r, probe (scale p) a u.2.2.1 i r) *
        (∑ t, probe (scale p) b u.2.2.2 j t) else 0) := by
  unfold tint
  iterate 4 rw [sweep_one laws pay (by simpa using mem) k a₀ b₀]
  by_cases h : u.1 = o
  · simp only [h,ite_true,Fintype.sum_bool,add_mul,mul_add]
    ac_rfl
  simp [h]

theorem count4 (r t : Bool → Bool → Bit) (v w : Bool → Bit)
    (eq : ∀ i j, r i j = t i j + v i*w j) :
    ∑ i, ∑ j, r i j = (∑ i, ∑ j, t i j) + (∑ i, v i)*(∑ j, w j) := by
  rw [sum_mul]
  simp only [eq,sum_add_distrib,mul_sum]

theorem spot_sum (p : Dial) (o : ℕ) (a b : Rays.Stamp) (s : Sparse) :
    spot p o a b s = ∑ i, ∑ j, sweep p o a b i j s := by
  simp only [spot,Rays.total,Rays.plus,Fintype.sum_bool]

theorem spot_one (laws : Legal p) (pay : Good (scale p) u)
    (mem : Grid.space (depthD p) (scale p) ≤ s.size)
    (k : 2*o+1 < scale p) (a₀ : Small (scale p) a) (b₀ : Small (scale p) b) :
    spot p o a b (tint p u s) = spot p o a b s +
      (if u.1 = o then Rays.contact (a,u.2.2.1) * Rays.contact (b,u.2.2.2) else 0) := by
  rw [spot_sum,spot_sum]
  by_cases h : u.1 = o
  · rw [ite_eq_left h,← probes a₀ pay.first,← probes b₀ pay.last]
    apply count4
    intro i j
    rw [sweep_tint laws pay mem k a₀ b₀,ite_eq_left h]
  simp [sweep_tint laws pay mem k a₀ b₀,h]

end GMP.Panels.Thick.Measure

namespace GMP.Panels.Thick.Measure

open GMP.Near GMP.Cost GMP.Near.Micro GMP.Near.Fixed GMP.Near.Geo GMP.Queries.Digit
open GMP.Reduction.ArrayCode Finset
variable {X Y Z S : Type} {w m n : X → ℕ} {f : X → Y} {g : X → Z}
  {c : X → Ancestry.Charts} {T : X → Sparse} {H u v : X → ℕ} {test : X → ℕ → Bool}

open GMP.Panels.Thick.Navigation


variable {N : ℕ}

open GMP.Rays
variable {a b c d : Rays.Stamp} {x y z : ℕ} {i j : Bool} {s : Sparse}
variable {p : Dial} {u : Sample} {o : ℕ} {A : Array Sample} {L : List Sample}


def one (o : ℕ) (a : Rays.Stamp) (u : Sample) :=
  if u.1=o then Rays.contact (a,u.2.2.1) * u.2.1 else 0
def two (o : ℕ) (a b : Rays.Stamp) (u : Sample) :=
  if u.1=o then Rays.contact (a,u.2.2.1) * Rays.contact (b,u.2.2.2) else 0

def init (p : Dial) : Scan :=
  (blank (Digits.space (slices p) (level p) (scale p)),blank (Grid.space (depthD p) (scale p)))
def feed (p : Dial) (v : Scan) (u : Sample) : Scan := (paint p u v.1,tint p u v.2)
def parcel (p : Dial) (L : List Sample) := L.foldl (feed p) (init p)

theorem parcel_size (p : Dial) (L : List Sample) :
    (parcel p L).1.size = Digits.space (slices p) (level p) (scale p) ∧
      (parcel p L).2.size = Grid.space (depthD p) (scale p) := by
  induction L using List.reverseRecOn with
  | nil => simp [parcel,init]
  | append_singleton L a ih =>
    simpa only [parcel,List.foldl_append,List.foldl_cons,List.foldl_nil,feed,
      paint_size,tint_size] using ih

theorem look_value (laws : Legal p) (pay : ∀ u ∈ L, Good (scale p) u)
    (k : 2*o+1 < scale p) (a₀ : Small (scale p) a) :
    look p o a (parcel p L).1 = (L.map (one o a)).sum := by
  induction L using List.reverseRecOn with
  | nil => simp [look,tick,Rays.plus,parcel,init,Digits.empty,parity]
  | append_singleton L u ih =>
    have got : Good (scale p) u := pay _ (by simp)
    specialize ih (fun z h => pay z (by simp [h]))
    have eq : parcel p (L ++ [u]) = feed p (parcel p L) u := by simp [parcel]
    rw [eq,feed,look_one laws got (parcel_size p L).1.ge k a₀,ih]
    simp [one]

theorem spot_value (laws : Legal p) (pay : ∀ u ∈ L, Good (scale p) u)
    (k : 2*o+1 < scale p) (a₀ : Small (scale p) a) (b₀ : Small (scale p) b) :
    spot p o a b (parcel p L).2 = (L.map (two o a b)).sum := by
  induction L using List.reverseRecOn with
  | nil => simp [spot,sweep,Rays.total,Rays.plus,parcel,init,Grid.empty,parity,gate]
  | append_singleton L u ih =>
    have got : Good (scale p) u := pay _ (by simp)
    specialize ih (fun z h => pay z (by simp [h]))
    have eq : parcel p (L ++ [u]) = feed p (parcel p L) u := by simp [parcel]
    rw [eq,feed,spot_one laws got (parcel_size p L).2.ge k a₀ b₀,ih]
    simp [two]

end GMP.Panels.Thick.Measure
