import FastLDMI.Blocking.Landscape

/-! Recover two-coordinate directions from the recorded low paths and
from the saved pivots of a high shell. -/

namespace FastLDMI.Blocking.Layers
open LDMI Pf Finset Records Forest

variable {U V K : Type} [Field K] [DecidableEq U] [Fintype U] [DecidableEq V] [Fintype V]
    {R : Records U K} {o u : U} {h : ℕ} {t : ℤ} {rows : U → Word V K}
    {P : Steps U} {F : List (Arc U)} {L S : List (Entry U V K)}

omit [Fintype V] in
theorem Realized.support {e : Entry U V K} (w : Realized R o rows t e) {T : Finset V}
    (a : ∀ i, R.g i = t → Supp T (Word.decode (rows i))) : Supp T (Word.vector e) := by
  refine w.direction.symm.supp (mix_supp ?_)
  intro i _ nz
  have b := w.group.count nz
  have c := w.count
  exact a i (by omega)

theorem Spans.menu (w : Spans R o rows t L) (m : Word.Menu L S) : Output R o rows t S where
  realized e h := w.realized e (m.sub.subset h)
  detects z h k := w.detects z h ((m.tests z).mp k)
  used := m.used
  bound _ a := m.bound _ fun e h => (w.realized e h).support a

omit [Fintype V] in
theorem Path.produce {L : List U} (p : Path R o u L) (g : R.g u = t) (rows : U → Word V K) :
    Realized R o rows t (rows u,L,[]) := by
  have k : R.Direction o t (parse R.m L) (basis u) := .inl ⟨_,p.trail,g,rfl⟩
  have r := k.sound.2.1
  have hu := ((cof_ne R.alt).mp ((r.ne u).mpr (by simp [basis]))).1
  have m := r.mix (values rows) (insert o (parse R.m L))
  rw [mix_basis _ hu] at m
  have eq : records R.m (L,[]) = parse R.m L := by simp [records,parse]
  refine ⟨by rw [eq]; exact k.sound.1,by rw [eq]; exact k.count,?_,by rw [eq]; exact m⟩
  simpa [g] using p.length

def low (g : U → ℤ) (P : Steps U) (rows : U → Word V K) (t : ℤ) (u : U) :=
  if g u = t then (P u).map (fun L => (rows u,L,([] : List U))) else none

omit [DecidableEq U] [Fintype U] [DecidableEq V] [Fintype V] in
theorem low_cases {e : Entry U V K} {u : U} :
    low R.g P rows t u = some e ↔ R.g u = t ∧ ∃ L, P u = some L ∧ (rows u,L,[]) = e := by
  by_cases b : R.g u = t <;> simp [low,b]

theorem low_spans (a : Plane R o h) (p : Seen R o P h) (mid : t ≤ h)
    {all : List U} (cover : ∀ i, i ∈ all) :
    Spans R o rows t (all.filterMap (low R.g P rows t)) where
  realized e he := by
    obtain ⟨u,_,k⟩ := List.mem_filterMap.mp he
    obtain ⟨g,L,w,rfl⟩ := low_cases.mp k
    exact (p.valid u L w).1.produce g rows
  detects z d silent := by
    obtain ⟨v,g,nz⟩ := (candidates a.base z).mp d
    rcases g with ⟨u,r,e,rfl⟩|⟨u,x,y,w,_,⟨Q,k⟩,_,rfl⟩
    · obtain ⟨L,v⟩ := p.full u (e.le.trans mid) r
      exact nz (silent _ (List.mem_filterMap.mpr ⟨u,cover _,low_cases.mpr ⟨e,L,v,rfl⟩⟩))
    have := k.high
    have := a.even
    omega

def layer (A : U → U → K) (m : U → U) (g : U → ℤ) (t : ℤ) (i x : U) :=
  if g x = t then A (m i) x else 0

def payload (P : Steps U) (m : U → U) (B : U → U → K) (rows : U → Word V K)
    (e : Label U) (i : U) : Entry U V K :=
  (Word.blend (B i e.1.1) (rows e.1.2) (B i e.1.2) (rows e.1.1),
    (P (m i)).getD [],sequence (original e))

def usingRows (f : U → Entry U V K) : Pair U → List (Entry U V K)
  | none => []
  | some (i,none) => [f i]
  | some (i,some j) => [f i,f j]

omit [Field K] [DecidableEq U] [Fintype U] [DecidableEq V] [Fintype V] in
theorem usingRows_mem (f : U → Entry U V K) (s : Pair U) (w : Entry U V K) :
    w ∈ usingRows f s ↔ ∃ i, picked s i ∧ f i = w := by
  rcases s with _|⟨i,_|j⟩ <;> simp [usingRows,picked] <;> grind

def batch (P : Steps U) (m : U → U) (B : U → U → K) (rows : U → Word V K)
    (e : Label U) := usingRows (payload P m B rows e) e.2.2

omit [DecidableEq U] [Fintype U] [DecidableEq V] [Fintype V] in
theorem batch_length (P : Steps U) (m : U → U) (B : U → U → K) (rows : U → Word V K)
    (e : Label U) : (batch P m B rows e).length ≤ 2 := by
  unfold batch
  rcases e.2.2 with _|⟨i,_|j⟩ <;> simp [usingRows]

abbrev field (R : Records U K) (t : ℤ) := layer R.A R.m R.g t
abbrev flags (R : Records U K) (P : Steps U) (i : U) := active R.m P i = true

structure Shell (R : Records U K) (o : U) (P : Steps U)
    (h : ℕ) (t : ℤ) (F : List (Arc U)) (N : List (Label U)) : Prop where
  plane : Plane R o h
  paths : Seen R o P h
  high : (h:ℤ) < t
  net : Net R P t F
  labels : Labelled (flags R P) (field R t) F N

variable {N : List (Label U)} {e : Label U} {i : U}

theorem Shell.gold (a : Shell R o P h t F N) (he : e ∈ N) : GoldArc R t (original e) := by
  apply a.net.valid
  rw [← a.labels.projects]
  exact List.mem_map_of_mem he

theorem Shell.pivot (a : Shell R o P h t F N) (he : e ∈ N) (hi : picked e.2.2 i) :
    Path R o (R.m i) ((P (R.m i)).getD []) ∧ R.g (R.m i) = R.D-t ∧
    (Edge R.A (R.m i) e.1.1 ∨ Edge R.A (R.m i) e.1.2) := by
  obtain ⟨w,k⟩ := (a.labels.basis e he).member hi
  obtain ⟨L,r⟩ := Option.isSome_iff_exists.mp w
  have gx : R.g e.1.1 = t := (a.gold he).valid.xlevel
  have gy : R.g e.1.2 = t := (a.gold he).valid.ylevel
  simp only [field,layer,gx,gy,if_true] at k
  refine ⟨by rw [r]; exact (a.paths.valid _ _ r).1,?_,k⟩
  rcases k with b|b <;> have := R.contact b <;> omega

omit [Fintype V] in
theorem Shell.payload_eq (a : Shell R o P h t F N) (b : FitPair R o rows)
    (he : e ∈ N) (hi : picked e.2.2 i) :
    Word.vector (payload P R.m (field R t) rows e i) =
      R.turn (values rows) (R.m i) e.1.1 e.1.2 := by
  obtain ⟨p,g,k⟩ := a.pivot he hi
  have gx : R.g e.1.1 = t := (a.gold he).valid.xlevel
  have gy : R.g e.1.2 = t := (a.gold he).valid.ylevel
  have w : Word.Compatible (rows e.1.2) (rows e.1.1) :=
    b.ok ⟨_,p.trail⟩ g (a.gold he).edge k
  simp only [Word.vector,payload,field,layer,gx,gy,if_true,Word.decode_blend _ _ w]
  rfl

omit [Fintype V] in
theorem Shell.produce (a : Shell R o P h t F N) (b : FitPair R o rows)
    (he : e ∈ N) (hi : picked e.2.2 i) :
    Realized R o rows t (payload P R.m (field R t) rows e i) := by
  obtain ⟨p,g,k⟩ := a.pivot he hi
  have q := (a.gold he).valid
  have z : R.Direction o t (records R.m (payload P R.m (field R t) rows e i).2)
      (bend R.A (R.m i) e.1.1 e.1.2) :=
    .inr ⟨_,_,_,_,_,p.trail,g,q,rfl,k,rfl⟩
  refine ⟨z.sound.1,z.count,?_,?_⟩
  · have l := p.length
    have w := (a.gold he).length
    simp only [payload,Nat.cast_add]; omega
  have m := z.sound.2.1.mix (values rows) (insert o (records R.m (payload P R.m (field R t) rows e i).2))
  rw [a.payload_eq b he hi]
  have left : e.1.1 ∈ insert o (records R.m (payload P R.m (field R t) rows e i).2) :=
    mem_insert_of_mem (mem_union_right _ q.left)
  have right : e.1.2 ∈ insert o (records R.m (payload P R.m (field R t) rows e i).2) :=
    mem_insert_of_mem (mem_union_right _ q.right)
  rw [mix_bend _ _ left right] at m
  exact m

end FastLDMI.Blocking.Layers
