import Rank2.Internal.Mask

/-! Compute an ordering from adjacency alone, with one linear scan
per inserted vertex. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Internal.Cut.Queue
open Frag

abbrev Sheet (m : ℕ) := Both (Mask m) (Both (Mask m) (Both (Track m) (Track m)))
abbrev Context (m : ℕ) := Both (Edges m) (Sheet m)
abbrev Pick (m : ℕ) := Both (Context m) (AddrV m)

variable {m k : ℕ} {A : Type} [Monoid A] {G : Web (Fin m) A}
    {o u v : Fin m} {S : Set (Fin m)} {σ f : Fin m → Fin m} {r : Fin m → ℕ}
    {K : Type} [Field K] [DecidableEq K] {g : Gauge K}

def pack (G : Web (Fin m) A) (o : Fin m) (S : Set (Fin m)) (σ f : Fin m → Fin m) :
    Sheet m K := (included S,included (front G o S),σ,f)

def init (o : Fin m) : Code (Edges m) (Sheet m) :=
  .pair (emptyMask m)
    (.pair (.write (emptyMask m) (.addr o) (.flag true)) (.pair (identity m) (identity m)))

theorem init_ok (g : Gauge K) (G : Web (Fin m) A) (o : Fin m) :
    Cost g (init o) (adj G) (pack G o ∅ id id) (12*m+3) 0 := by
  have hm := empty_ok (D := Edges m) g (adj G) m
  have hi := identity_ok (D := Edges m) g (adj G) m
  have hf := hm.write (Cost.flag g (A := Edges m) (adj G) true) o
  have he : insert o (∅ : Set (Fin m)) = front G o ∅ := by ext; simp [front]
  rw [write_mask,he] at hf
  exact (hm.pair (hf.pair (hi.pair hi))).weaken (by omega) le_rfl

def candidate (x : Fin m) : Code (Context m) Flag :=
  both (.atIdx (.seq (.seq .snd .snd) .fst) x) (opposite (.atIdx (.seq .snd .fst) x))

def take (o : Fin m) : Code (Context m) (AddrV m) :=
  seek candidate .addr (.addr o)

theorem take_ok (g : Gauge K) (hs : Trail G o k S σ f r) (hk : k < m)
    (hl : Linked G Set.univ) :
    Yields g (take o) (adj G,pack G o S σ f)
      (fun x => x ∈ front G o S ∧ x ∉ S) (m*9+1) 0 := by
  have h := Peek.snd (A := Edges m) (B := Sheet m) g (adj G) (pack G o S σ f)
  have hf := h.right.left.cost (low_mask g (front G o S))
  have hm := h.left.cost (low_mask g S)
  have hp (x : Fin m) : Tests g (candidate x) (adj G,pack G o S σ f)
      (x ∈ front G o S ∧ x ∉ S) 8 0 := (at_mask hf x).both (at_mask hm x).opposite
  have H := Yields.seek (D := AddrV m) (A := Context m) (K := K) (q := fun x : Fin m => .addr x)
    (r := .addr o) (R := fun x => x ∈ front G o S ∧ x ∉ S) (w' := 1) hp
    (fun x hx => ⟨x, Cost.addr ..,hx⟩) (fun hn => by
      obtain ⟨x,hx⟩ := hs.next hk hl
      exact False.elim (hn x hx))
  rw [Fintype.card_fin] at H
  exact H

def change (i : Fin m) : Code (Pick m) (Sheet m) :=
  let q : Code (Pick m) (Sheet m) := .seq .fst .snd
  let seen := q.seq .fst
  let use := (q.seq .snd).seq .fst
  let walk := ((q.seq .snd).seq .snd).seq .fst
  let par := ((q.seq .snd).seq .snd).seq .snd
  let mat : Code (Pick m) (Edges m) := .seq .fst .fst
  .pair (.write seen .snd (.flag true))
    (.pair (.tab (fun x => either (use.atIdx x) (.read (mat.atIdx x) .snd)))
      (.pair (.write walk (.addr i) .snd)
        (.tab (fun x => .cond (use.atIdx x) (par.atIdx x) .snd))))

theorem change_ok (g : Gauge K) (hu : u ∈ front G o S) (i : Fin m)
    (σ f : Fin m → Fin m) :
    Cost g (change i) ((adj G,pack G o S σ f),u)
      (pack G o (insert u S) (Function.update σ i u) (Trail.assign G o S f u)) (16*m+4) 0 := by
  classical
  have h := Peek.fst (A := Context m) (B := AddrV m) g (adj G,pack G o S σ f) u
  have hv := (Peek.snd (A := Context m) (B := AddrV m) g (adj G,pack G o S σ f) u).cost
    (h := 0) trivial
  have ha := h.left.cost (low_adj g G)
  have hs := h.right.left.cost (low_mask g S)
  have hf := h.right.right.left.cost (low_mask g (front G o S))
  have hw := h.right.right.right.left.cost (low_track g σ)
  have hp := h.right.right.right.right.cost (low_track g f)
  have hs' := hs.set hv (Cost.flag g (A := Pick m) ((adj G,pack G o S σ f),u) true)
  change Cost (A := Pick m) (B := Mask m) g _ _ (Function.update (included S) u true) _ _ at hs'
  rw [write_mask] at hs'
  have hf' := tab_mask (S := front G o (insert u S)) (fun x =>
    ((at_mask hf x).either (Tests.make ((ha.get x).read hv)
      (mem_adj (G := G) (v := x) (u := u)))).iff (Trail.near hu x).symm)
  have hw' := hw.write hv i
  change Cost (A := Pick m) (B := Track m) g _ _ (Function.update σ i u) _ _ at hw'
  have hp' := tab_track (f := Trail.assign G o S f u) (fun x =>
    (at_mask hf x).choose (p := .atIdx (.seq (.seq (.seq (.seq .fst .snd) .snd) .snd) .snd) x) (q := .snd) (w' := 2) (h' := 0)
      (fun hx => by rw [Trail.assign,ite_eq_left hx]; exact hp.get x)
      (fun hx => by rw [Trail.assign,ite_eq_right hx]; exact hv.weaken (by decide) le_rfl))
  exact (hs'.pair (hf'.pair (hw'.pair hp'))).weaken (by omega) le_rfl



def advance (o : Fin m) : (k : ℕ) → k ≤ m → Code (Edges m) (Sheet m)
  | 0, _ => init o
  | k+1, h => .keep (advance o k (by omega)) (.keep (take o) (change ⟨k,h⟩))

def walked (G : Web (Fin m) A) (o : Fin m) (k : ℕ) (z : Sheet m K) :=
  ∃ S σ f r, Trail G o k S σ f r ∧ z = pack G o S σ f

def traceW (m k : ℕ) := 12*m+3+k*(25*m+5)

theorem advance_ok (g : Gauge K) (o : Fin m) (k : ℕ) (hk : k ≤ m) (hl : Linked G Set.univ) :
    Yields g (advance o k hk) (adj G) (walked G o k) (traceW m k) 0 := by
  induction k with
  | zero =>
    rw [advance,traceW,zero_mul,add_zero]
    exact ⟨_,init_ok g G o,∅,id,id,_,Trail.start G o,rfl⟩
  | succ k ih =>
    obtain ⟨_,hc,S,σ,f,r,hs,rfl⟩ := ih (by omega)
    obtain ⟨u,ht,hu,hn⟩ := take_ok g hs hk hl
    have hm := change_ok g hu ⟨k,hk⟩ σ f
    rw [advance]
    refine ⟨_,(hc.keep (ht.keep hm)).weaken ?_ le_rfl,_,_,_,_,hs.add hk hu hn,rfl⟩
    unfold traceW
    rw [Nat.succ_mul k]
    omega

def order (o : Fin m) : Code (Edges m) (Both (Track m) (Track m)) :=
  .seq (advance o m le_rfl) (.seq .snd .snd)

theorem order_ok (g : Gauge K) (o : Fin m) (hl : Linked G Set.univ) :
    ∃ (p : Priority G) (σ : Fin m → Fin m), p.root = o ∧ Ordered p σ ∧
      Cost g (order o) (adj G) (σ,p.parent) (traceW m m) 0 := by
  obtain ⟨_,hc,S,σ,f,r,hs,rfl⟩ := advance_ok g o m le_rfl hl
  obtain ⟨p,hp,hf,ht⟩ := hs.finish
  refine ⟨p,σ,hp,ht,?_⟩
  rw [hf]
  have he := (Peek.snd (A := Mask m) (B := Both (Mask m) (Both (Track m) (Track m)))
    g (included S) (included (front G o S),σ,f)).right.cost (h := 0)
      ⟨low_track g σ,low_track g f⟩
  exact (hc.seq he).weaken le_rfl le_rfl

end Rank2.Internal.Cut.Queue

