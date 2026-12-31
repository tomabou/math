import Rank2.Internal.SpinReset

/-! Assemble the secondary classification: extract the cluster on
the displaced graph, reset its centers with respect to the old graph,
and pack the new preferred list. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Internal.Sack.Spin
open Cut Frag
open Bag (Graph Cluster)

abbrev MapInput (m : ℕ) := Both (Edges m) (Both (Edges m) (ListW m))
abbrev Area (m : ℕ) := Both (Edges m) (Anchors m)
abbrev Pieces (m : ℕ) := Both (Area m) (Track m)
abbrev Branch (m : ℕ) := Both (ListW m) (Track m)

variable {m n : ℕ} {K : Type} [Field K] [DecidableEq K] {g : Gauge K}
    {h f : Fin m → Fin m} {τ : Fin n → Fin m} {E Z : Fin m → Fin m → Prop}
    {r : Directory m} {o : Fin m}

def mapInput (E Z : Fin m → Fin m → Prop) (r : Directory m) : MapInput m K :=
  (Bag.matrix E,Bag.matrix Z,r)

def area (E Z : Fin m → Fin m → Prop) (r : Directory m) (τ : Fin n → Fin m) : Area m K :=
  (Bag.matrix E,anchors Z r τ)

def prepareMap (m : ℕ) : Code (MapInput m) (Area m) :=
  .pair .fst (.pair (.pair (.seq .snd .fst) (.seq (.seq .snd .snd) .snd))
    (.seq (.seq .snd .snd) (bitmap m)))

theorem prepareMap_ok (g : Gauge K) (E Z : Fin m → Fin m → Prop) (hr : Lists r τ) :
    Cost g (prepareMap m) (mapInput E Z r) (area E Z r τ) (bitmapW m) 12 := by
  have hl := Peek.fst (A := Edges m) (B := Both (Edges m) (ListW m))
    g (Bag.matrix E) (Bag.matrix Z,r)
  have hh := Peek.snd (A := Edges m) (B := Both (Edges m) (ListW m))
    g (Bag.matrix E) (Bag.matrix Z,r)
  have hu := hl.cost (h := 0) (fun _ _ => trivial)
  have hv := hh.left.cost (h := 0) (fun _ _ => trivial)
  have ht := hh.right.right.cost (low_track g r.2)
  have hm := hu.pair ((hv.pair ht).pair ((bitmap_ok g hr).pull hh.right))
  rw [zero_add,zero_add,zero_add] at hm
  exact hm

def extract (o : Fin m) : Code (Anchors m) (Track m) :=
  .seq (.pair (.seq .fst .fst) (roots o)) (Bag.extract o)

def extractW (m : ℕ) := rootsW m + Bag.extractW m

theorem extract_ok (g : Gauge K) (hr : Lists r τ) (ho : o.val = 0) (hg : Graph Z)
    (ht : Naji.Prime (Bag.induce Z τ)) (hi : Function.Injective τ) :
    ∃ h, Cost g (extract o) (anchors Z r τ) h (extractW m) 12 ∧
      ∃ i j k, Cluster Z (τ i) (τ j) (τ k) h := by
  obtain ⟨x,hx,hy,i,j,k,he,hj,hk⟩ := roots_ok g hr ho hg ht hi
  obtain ⟨h,hh,hc⟩ := Bag.extract_ok (rs := x) g ho hy
  have hl := Peek.fst (A := Network m) (B := Mask m) g (Bag.matrix Z,r.2) (included (Set.range τ))
  have hu := hl.left.cost (h := 0) (fun _ _ => trivial)
  have hd := (hu.pair hx).seq hh
  rw [zero_add] at hd
  exact ⟨h,hd,i,j,k,by rwa [he,hj,hk]⟩

def listClasses (m : ℕ) : Code (Pieces m) (Census m) :=
  .pair .snd (.pair (.seq (.seq .fst .snd) .snd)
    (.seq (.pair (.seq .fst .fst) .snd) (activity m)))

theorem listClasses_ok (g : Gauge K) (E Z : Fin m → Fin m → Prop)
    (r : Directory m) (τ : Fin n → Fin m) (h : Fin m → Fin m) :
    Cost g (listClasses m) (area E Z r τ,h) (census E h τ) (activityW m) 12 := by
  have hl := Peek.fst (A := Area m) (B := Track m) g (area E Z r τ) h
  have hh := Cost.snd (A := Area m) (area E Z r τ) (low_track g h)
  have hm := hl.right.right.cost (low_mask g (Set.range τ))
  have ht := hl.left.cost (h := 0) (fun _ _ => trivial)
  have hu := hh.pair (hm.pair ((ht.pair hh).seq (activity_ok g E h)))
  rw [zero_add,zero_add,zero_add,zero_add] at hu
  exact hu

def relabel (o : Fin m) : Code (Area m) (Track m) :=
  .keep (.seq .snd (extract o)) (.seq (listClasses m) (center m))

def relabelW (m : ℕ) := extractW m + (activityW m + (holdersW m + m*5))

def Partitioned (E Z : Fin m → Fin m → Prop) (τ : Fin n → Fin m) (p : Fin m → Fin m) :=
  ∃ h f x y z, Cluster Z x y z h ∧ Reset E h f τ ∧ p = f ∘ h

theorem relabel_ok (g : Gauge K) (hr : Lists r τ) (ho : o.val = 0)
    (hg : Graph E) (hz : Graph Z) (hu : Naji.Prime (Bag.induce E τ))
    (ht : Naji.Prime (Bag.induce Z τ)) (hi : Function.Injective τ) :
    Yields g (relabel o) (area E Z r τ) (Partitioned E Z τ) (relabelW m) 12 := by
  obtain ⟨h,hh,i,j,k,hc⟩ := extract_ok g hr ho hz ht hi
  have hp := hh.pull (Peek.snd (A := Edges m) g (Bag.matrix E) (anchors Z r τ))
  obtain ⟨f,hf,hd⟩ := center_ok g hg (separate hc ht) hu
  exact ⟨_,hp.keep ((listClasses_ok g E Z r τ h).seq hd),h,f,_,_,_,hc,hf,rfl⟩

def classifyAt (o : Fin m) : Code (MapInput m) (Branch m) :=
  .seq (.seq (prepareMap m) (relabel o)) (.pair (roster m) .arg)

def classifyW (m : ℕ) := bitmapW m + relabelW m + rosterW m

def Organized (E Z : Fin m → Fin m → Prop) (τ : Fin n → Fin m) (v : Directory m × (Fin m → Fin m)) :=
  Partitioned E Z τ v.2 ∧ ∃ n, ∃ σ : Fin n → Fin m, Lists v.1 σ ∧ Slots (Bag.heads v.2) σ

theorem classify_ok (g : Gauge K) (hr : Lists r τ) (ho : o.val = 0)
    (hg : Graph E) (hz : Graph Z) (hu : Naji.Prime (Bag.induce E τ))
    (ht : Naji.Prime (Bag.induce Z τ)) (hi : Function.Injective τ) :
    Yields g (classifyAt o) (mapInput E Z r) (Organized E Z τ) (classifyW m) 12 := by
  obtain ⟨p,hp,he⟩ := relabel_ok g hr ho hg hz hu ht hi
  obtain ⟨r',n',σ,hl,hs,hc⟩ := roster_ok g p ho
  exact ⟨_,((prepareMap_ok g E Z hr).seq hp).seq (hc.pair (Cost.arg (low_track g p))),
    he,_,σ,hl,hs⟩

end Rank2.Internal.Sack.Spin

