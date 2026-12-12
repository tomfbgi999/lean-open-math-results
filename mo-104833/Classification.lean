import Mathlib.Init
import Mathlib.Data.Nat.Find


namespace OMA.S_mo_104833

/-- A finite simple undirected graph on `n` vertices `Fin n`. -/
structure SimpleGraph (n : Nat) where
  adj : Fin n → Fin n → Prop
  symm : ∀ u v, adj u v → adj v u
  loopless : ∀ u, ¬ adj u u

/-- `H` occurs as an induced subgraph of `G`. -/
def HasInduced {n m : Nat} (G : SimpleGraph n) (H : SimpleGraph m) : Prop :=
  ∃ f : Fin m → Fin n,
    (∀ i j, f i = f j → i = j) ∧
    (∀ i j, G.adj (f i) (f j) ↔ H.adj i j)

/-- The complement graph `Ḡ` of a simple graph `G`. -/
def complGraph {n : Nat} (G : SimpleGraph n) : SimpleGraph n where
  adj u v := u ≠ v ∧ ¬ G.adj u v
  symm _ _ h := ⟨h.1.symm, fun hadj => h.2 (G.symm _ _ hadj)⟩
  loopless _ h := h.1 rfl

/-- The path graph `P_k` on `k` vertices. -/
def pathGraph (k : Nat) : SimpleGraph k where
  adj i j := i.val + 1 = j.val ∨ j.val + 1 = i.val
  symm _ _ h := h.symm
  loopless _ h := by omega

/-- The cycle graph `C_k` on `k` vertices (for `k ≥ 3`). -/
def cycleGraph (k : Nat) : SimpleGraph k where
  adj i j :=
    k ≥ 3 ∧
      (i.val + 1 = j.val ∨ j.val + 1 = i.val ∨
        (i.val = 0 ∧ j.val + 1 = k) ∨ (j.val = 0 ∧ i.val + 1 = k))
  symm _ _ h := ⟨h.1, by omega⟩
  loopless _ h := by omega

/-- The antihole graph `C̄_k`, complement of the `k`-cycle. -/
def antiholeGraph (k : Nat) : SimpleGraph k := complGraph (cycleGraph k)

/-- A graph is Berge if it contains no induced odd hole or odd antihole of length `≥ 5`. -/
def IsBerge {n : Nat} (G : SimpleGraph n) : Prop :=
  ∀ k, k ≥ 5 → k % 2 = 1 →
    ¬ HasInduced G (cycleGraph k) ∧ ¬ HasInduced G (antiholeGraph k)

/-- The exact graph class of MathOverflow 104833: Berge, no `C̄_6`,
    no even hole or antihole of length `≥ 8`, and `P_6`-free. -/
def IsMO104833 {n : Nat} (G : SimpleGraph n) : Prop :=
  IsBerge G ∧
  ¬ HasInduced G (antiholeGraph 6) ∧
  (∀ k, k ≥ 8 → k % 2 = 0 →
    ¬ HasInduced G (cycleGraph k) ∧ ¬ HasInduced G (antiholeGraph k)) ∧
  ¬ HasInduced G (pathGraph 6)

end OMA.S_mo_104833

namespace LocalClassification
open OMA.S_mo_104833

universe u
variable {V : Type u} {R : V → V → Prop} {U : V → Prop} {x y z : V}

/-- A walk, with its length measured in edges. -/
def Walk (R : V → V → Prop) (U : V → Prop) (x y : V) (d : Nat) (f : Nat → V) :=
  f 0 = x ∧ f d = y ∧ (∀ i, i ≤ d → U (f i)) ∧
    ∀ i, i < d → R (f i) (f (i+1))

/-- A cut in the subgraph selected by U. -/
def Separated (R : V → V → Prop) (U : V → Prop) (x y : V) : Prop :=
  ∃ S : V → Prop, S x ∧ ¬ S y ∧ ∀ a b, U a → U b → S a → R a b → S b

theorem noWalk (hx : U x) :
    Separated R U x y ↔ ¬ ∃ d f, Walk R U x y d f := by
  constructor
  · rintro ⟨S, h, nh, step⟩ ⟨d, f, h0, hd, mem, edge⟩
    have hs : ∀ i, i ≤ d → S (f i) := by
      intro i
      induction i with
      | zero => exact fun _ => h0.symm ▸ h
      | succ i ih =>
        intro hi
        exact step _ _ (mem i (by omega)) (mem _ hi) (ih (by omega)) (edge i hi)
    exact nh (hd ▸ hs d (Nat.le_refl d))
  · intro h
    refine ⟨fun a => ∃ d f, Walk R U x a d f, ⟨0, fun _ => x, rfl, rfl,
      fun _ _ => hx, fun _ hi => by omega⟩, h, ?_⟩
    rintro a b _ hb ⟨d,f,h0,hd,mem,edge⟩ hab
    refine ⟨d+1,fun i => if i ≤ d then f i else b, by simp [h0], by simp [Nat.not_succ_le_self], ?_, ?_⟩
    · intro i _
      dsimp
      split
      · exact mem _ ‹_›
      · exact hb
    · intro i hi
      dsimp
      by_cases lt : i < d
      · rw [if_pos (by omega), if_pos (by omega)]
        exact edge i lt
      · have : i = d := by omega
        subst i
        simpa [hd,Nat.not_succ_le_self] using hab

private theorem shortest (h : ∃ d f, Walk R U x y d f) :
    ∃ d f, Walk R U x y d f ∧
      ∀ i j, i < j → j ≤ d → f i ≠ f j ∧ (R (f i) (f j) ↔ j = i+1) := by
  classical
  let d := Nat.find h
  obtain ⟨f,hf⟩ := Nat.find_spec h
  change Walk R U x y d f at hf
  obtain ⟨h0,hd,mem,edge⟩ := hf
  refine ⟨d,f,⟨h0,hd,mem,edge⟩,?_⟩
  have shorten (i j : Nat) (hij : i < j) (hj : j ≤ d)
      (join : i = 0 ∧ f j = x ∨ 0 < i ∧ R (f (i-1)) (f j)) : False := by
    let g := fun k => if k < i then f k else f (j+(k-i))
    have smaller : Walk R U x y (i+(d-j)) g := by
      refine ⟨?_,?_,?_,?_⟩
      · rcases join with ⟨rfl,hx⟩ | ⟨hi,_⟩
        · simpa [g] using hx
        · simp [g,hi,h0]
      · unfold g
        rw [if_neg (by omega), show j + (i+(d-j)-i) = d by omega,hd]
      · intro k hk
        unfold g
        split <;> apply mem <;> omega
      · intro k hk
        unfold g
        by_cases a : k+1 < i
        · rw [if_pos (by omega),if_pos a]
          exact edge k (by omega)
        rw [if_neg a]
        by_cases b : k < i
        · rw [if_pos b,show j+(k+1-i) = j by omega]
          rcases join with ⟨_,_⟩ | ⟨_,hl⟩
          · omega
          · rwa [show k = i-1 by omega]
        rw [if_neg b,show j+(k+1-i) = j+(k-i)+1 by omega]
        exact edge _ (by omega)
    have le : d ≤ i+(d-j) := Nat.find_min' h ⟨g,smaller⟩
    omega
  intro i j hij hj
  constructor
  · intro eq
    apply shorten i j hij hj
    by_cases iz : i = 0
    · exact .inl ⟨iz,eq.symm.trans (by rwa [iz])⟩
    · refine .inr ⟨by omega,?_⟩
      rw [←eq]
      simpa [Nat.sub_add_cancel (show 1 ≤ i by omega)] using edge (i-1) (by omega)
  · constructor
    · intro e
      apply Classical.byContradiction
      intro ne
      exact shorten (i+1) j (by omega) hj (.inr ⟨by omega,e⟩)
    · rintro rfl
      exact edge _ (by omega)

/-- The two named endpoints plus vertices away from z that are not common neighbors. -/
def Zone (R : V → V → Prop) (z x y t : V) : Prop :=
  t = x ∨ t = y ∨ (t ≠ z ∧ ¬ R z t ∧ ¬ (R x t ∧ R t y))

def LocalCuts (R : V → V → Prop) : Prop :=
  ∀ z x y, R z x → R z y → x ≠ y → ¬ R x y →
    Separated R (Zone R z x y) x y

/-- Edges on increasing indices. With close=true the last vertex joins the first. -/
def Layout (R : V → V → Prop) (k : Nat) (close : Bool) (f : Nat → V) : Prop :=
  ∀ i j, i < j → j < k → f i ≠ f j ∧
    (R (f i) (f j) ↔ (j=i+1 ∨ close=true ∧ i=0 ∧ j+1=k))

theorem localCuts_iff (hl : ∀ v, ¬ R v v) :
    LocalCuts R ↔ ∀ k, 5 ≤ k → ¬ ∃ f, Layout R k true f := by
  constructor
  · rintro hc k hk ⟨f,H⟩
    have a := H 0 1 (by omega) (by omega)
    have b := H 0 (k-1) (by omega) (by omega)
    have c := H 1 (k-1) (by omega) (by omega)
    have sep := hc (f 0) (f 1) (f (k-1)) (a.2.mpr (by simp))
      (b.2.mpr (.inr ⟨rfl,rfl,by omega⟩)) c.1 (by
        intro e
        rcases c.2.mp e with h|⟨_,h,_⟩ <;> omega)
    apply (noWalk (x:=f 1) (U:=Zone R (f 0) (f 1) (f (k-1))) (Or.inl rfl)).mp sep
    refine ⟨k-2,fun i => f (i+1),rfl,by dsimp; rw [show k-2+1 = k-1 by omega],?_,?_⟩
    · intro i hi
      change Zone _ _ _ _ (f (i+1))
      by_cases ix : i+1 = 1
      · exact Or.inl (congrArg f ix)
      by_cases iy : i+1 = k-1
      · exact Or.inr (Or.inl (congrArg f iy))
      have h := H 0 (i+1) (by omega) (by omega)
      refine .inr (.inr ⟨Ne.symm h.1,?_,?_⟩)
      · intro e
        rcases h.2.mp e with e'|⟨_,_,e'⟩ <;> omega
      · rintro ⟨e1,e2⟩
        have e := (H 1 (i+1) (by omega) (by omega)).2.mp e1
        have g := (H (i+1) (k-1) (by omega) (by omega)).2.mp e2
        rcases e with e|⟨_,e,_⟩ <;> rcases g with g|⟨_,g,_⟩ <;> omega
    · intro i hi
      exact (H (i+1) (i+1+1) (by omega) (by omega)).2.mpr (.inl rfl)
  · intro H z x y zx zy ne xy
    apply (noWalk (U:=Zone R z x y) (Or.inl rfl)).mpr
    intro h
    obtain ⟨d,f,⟨h0,hd,mem,_⟩,P⟩ := shortest h
    subst x
    subst y
    have big : 3 ≤ d := by
      by_cases dz : d = 0
      · subst d; exact False.elim (ne rfl)
      have d2 : 2 ≤ d := by
        apply Classical.byContradiction
        intro hlt
        exact xy ((P 0 d (by omega) (by omega)).2.mpr (by omega))
      apply Classical.byContradiction
      intro hlt
      rcases mem 1 (by omega) with e|e|⟨_,_,e⟩
      · exact (P 0 1 (by omega) (by omega)).1 e.symm
      · exact (P 1 d (by omega) (by omega)).1 e
      · exact e ⟨(P 0 1 (by omega) (by omega)).2.mpr rfl,
          (P 1 d (by omega) (by omega)).2.mpr (by omega)⟩
    apply H (d+2) (by omega)
    refine ⟨fun i => Nat.casesOn i z f,?_⟩
    intro i j hij hj
    cases j with
    | zero => omega
    | succ j =>
      cases i with
      | succ i =>
        have p := P i j (by omega) (by omega)
        exact ⟨p.1,by simpa using p.2⟩
      | zero =>
        change z ≠ f j ∧ (R z (f j) ↔ _)
        by_cases l : j = 0
        · subst j
          exact ⟨fun e => hl z (e.symm ▸ zx), fun _ => .inl rfl,fun _ => zx⟩
        by_cases r : j = d
        · subst j
          exact ⟨fun e => hl z (e.symm ▸ zy), fun _ => .inr ⟨rfl,rfl,rfl⟩,fun _ => zy⟩
        rcases mem j (by omega) with e|e|⟨h1,h2,_⟩
        · exact False.elim ((P 0 j (by omega) (by omega)).1 e.symm)
        · exact False.elim ((P j d (by omega) (by omega)).1 e)
        · exact ⟨Ne.symm h1,fun e => False.elim (h2 e),by
            rintro (e|⟨_,_,e⟩) <;> omega⟩

/-- A clean extension to the left and one to the right of a short path. -/
def Ends (R : V → V → Prop) (r : Nat) (f : Nat → V) (a b : V) :=
  a ≠ b ∧ ∀ i, i < r → a ≠ f i ∧ f i ≠ b ∧
    (R a (f i) ↔ i=0) ∧ (R (f i) b ↔ i+1=r)

/-- For four vertices require the end sets to be complete to one another.
For five vertices forbid their simultaneous occurrence. -/
def EndTest (R : V → V → Prop) (r : Nat) : Prop :=
  ∀ f, Layout R r false f → ∀ a b, Ends R r f a b → r=4 ∧ R a b

private theorem restrictEnds {r : Nat} {b : Bool} {g : Nat → V}
    (L : Layout R (r+2) b g) :
    Layout R r false (fun i => g (i+1)) ∧
    Ends R r (fun i => g (i+1)) (g 0) (g (r+1)) := by
  constructor
  · intro i j ij jr
    have p := L (i+1) (j+1) (by omega) (by omega)
    simpa using p
  · refine ⟨(L 0 (r+1) (by omega) (by omega)).1,?_⟩
    intro i hi
    obtain ⟨u,v⟩ := L 0 (i+1) (by omega) (by omega)
    obtain ⟨w,t⟩ := L (i+1) (r+1) (by omega) (by omega)
    refine ⟨u,w,v.trans ?_,t.trans ?_⟩
    · constructor
      · rintro (e|⟨_,_,e⟩) <;> omega
      · exact fun h => .inl (by omega)
    · constructor
      · rintro (e|⟨_,e,_⟩) <;> omega
      · exact fun h => .inl (by omega)

private theorem appendEnds {r : Nat} {f : Nat → V} {a b : V} {c : Bool}
    (hr : 1 ≤ r) (L : Layout R r false f) (E : Ends R r f a b) (h : R a b ↔ c=true) :
    ∃ g, Layout R (r+2) c g := by
  refine ⟨fun i => if i=0 then a else if i=r+1 then b else f (i-1),?_⟩
  intro i j ij jr
  dsimp
  rw [if_neg (show j ≠ 0 by omega)]
  by_cases iz : i=0
  · rw [if_pos iz]
    by_cases je : j=r+1
    · rw [if_pos je]
      exact ⟨E.1,h.trans ⟨fun e => .inr ⟨e,iz,by omega⟩,by
        rintro (e|⟨e,_,_⟩)
        · omega
        · exact e⟩⟩
    rw [if_neg je]
    have p := E.2 (j-1) (by omega)
    refine ⟨p.1,p.2.2.1.trans ⟨fun _ => .inl (by omega),?_⟩⟩
    rintro (e|⟨_,_,e⟩) <;> omega
  rw [if_neg iz, if_neg (show i ≠ r+1 by omega)]
  by_cases je : j=r+1
  · rw [if_pos je]
    have p := E.2 (i-1) (by omega)
    refine ⟨p.2.1,p.2.2.2.trans ⟨fun _ => .inl (by omega),?_⟩⟩
    rintro (e|⟨_,e,_⟩) <;> omega
  rw [if_neg je]
  obtain ⟨u,v⟩ := L (i-1) (j-1) (by omega) (by omega)
  refine ⟨u,v.trans ⟨?_,?_⟩⟩
  · rintro (e|⟨e,_,_⟩)
    · exact .inl (by omega)
    · cases e
  · rintro (e|⟨_,e,_⟩) <;> exact .inl (by omega)

theorem fourTest : EndTest R 4 ↔ ¬ ∃ f, Layout R 6 false f := by
  constructor
  · rintro H ⟨f,L⟩
    have t := restrictEnds (r:=4) L
    have e := (H _ t.1 _ _ t.2).2
    rcases (L 0 5 (by decide) (by decide)).2.mp e with e|⟨e,_,_⟩ <;> cases e
  · intro h f L a b E
    refine ⟨rfl,Classical.byContradiction (fun ne => ?_)⟩
    exact h (appendEnds (c:=false) (by decide) L E (by simp [ne]))

theorem fiveTest : EndTest R 5 ↔
    (¬ ∃ f, Layout R 7 false f) ∧ (¬ ∃ f, Layout R 7 true f) := by
  constructor
  · intro H
    have aux (b : Bool) : ¬ ∃ f, Layout R 7 b f := by
      rintro ⟨f,L⟩
      have t := restrictEnds (r:=5) L
      cases (H _ t.1 _ _ t.2).1
    exact ⟨aux _,aux _⟩
  · rintro ⟨p,q⟩ f L a b E
    by_cases e : R a b
    · exact False.elim (q (appendEnds (c:=true) (by decide) L E (by simp [e])))
    · exact False.elim (p (appendEnds (c:=false) (by decide) L E (by simp [e])))

variable {n k : Nat} {G : SimpleGraph n}

private theorem layout_iff (hk : 3 ≤ k) (c : Bool) :
    HasInduced G (if c then cycleGraph k else pathGraph k) ↔
      ∃ f, Layout G.adj k c f := by
  let B := if c then cycleGraph k else pathGraph k
  have spec (i j : Fin k) (lt : i.val < j.val) :
      B.adj i j ↔ j.val=i.val+1 ∨ c=true ∧ i.val=0 ∧ j.val+1=k := by
    unfold B
    cases c <;> simp only [Bool.false_eq_true, ↓reduceIte, cycleGraph, pathGraph,
      true_and, false_and, or_false] <;> omega
  constructor
  · rintro ⟨e,inj,edges⟩
    let ix := fun i => if h : i < k then (⟨i,h⟩ : Fin k) else ⟨0,by omega⟩
    have val (i : Nat) (hi : i < k) : (ix i).val = i := by simp [ix,hi]
    refine ⟨fun i => e (ix i),?_⟩
    intro i j hij hj
    have vi := val i (by omega)
    have vj := val j hj
    refine ⟨fun a => ?_,(edges _ _).trans ?_⟩
    · have t := congrArg Fin.val (inj _ _ a)
      omega
    · exact (spec (ix i) (ix j) (by omega)).trans (by rw [vi,vj])
  · rintro ⟨f,L⟩
    have aux (i j : Fin k) (h : i.val < j.val) :
        f i ≠ f j ∧ (G.adj (f i) (f j) ↔ B.adj i j) := by
      have t := L _ _ h j.isLt
      exact ⟨t.1,t.2.trans (spec i j h).symm⟩
    refine ⟨fun i => f i,?_,?_⟩
    · intro i j e
      rcases Nat.lt_trichotomy i.val j.val with a|a|a
      · exact False.elim ((aux i j a).1 e)
      · exact Fin.ext a
      · exact False.elim ((aux j i a).1 e.symm)
    · intro i j
      change G.adj (f i) (f j) ↔ B.adj i j
      rcases Nat.lt_trichotomy i.val j.val with a|a|a
      · exact (aux i j a).2
      · have eq := Fin.ext a
        subst j
        exact ⟨fun t => False.elim (G.loopless _ t),fun t => False.elim (B.loopless _ t)⟩
      · have t := (aux j i a).2
        exact ⟨fun e => B.symm _ _ (t.mp (G.symm _ _ e)),
          fun e => G.symm _ _ (t.mpr (B.symm _ _ e))⟩

private theorem path_iff (hk : 3 ≤ k) :
    HasInduced G (pathGraph k) ↔ ∃ f, Layout G.adj k false f :=
  layout_iff hk false

private theorem cycle_iff (hk : 3 ≤ k) :
    HasInduced G (cycleGraph k) ↔ ∃ f, Layout G.adj k true f :=
  layout_iff hk true

private theorem complement_iff {H : SimpleGraph k} :
    HasInduced G (complGraph H) ↔ HasInduced (complGraph G) H := by
  constructor
  · rintro ⟨e,inj,E⟩
    refine ⟨e,inj,?_⟩
    intro i j
    change (e i ≠ e j ∧ ¬ G.adj (e i) (e j)) ↔ H.adj i j
    rw [E]
    exact ⟨fun t => Classical.byContradiction (fun h =>
      t.2 ⟨fun ij => t.1 (congrArg e ij),h⟩),
      fun h => ⟨fun eq => H.loopless i (by rwa [←inj i j eq] at h),
        fun p => p.2 h⟩⟩
  · rintro ⟨e,inj,E⟩
    refine ⟨e,inj,?_⟩
    intro i j
    change G.adj (e i) (e j) ↔ (i ≠ j ∧ ¬ H.adj i j)
    rw [←E]
    exact ⟨fun h => ⟨fun eq => G.loopless (e i) (by rwa [←eq] at h),fun p => p.2 h⟩,
      fun t => Classical.byContradiction (fun h => t.2 ⟨fun eq => t.1 (inj i j eq),h⟩)⟩

private theorem fiveAnti (h : HasInduced G (cycleGraph 5)) :
    HasInduced G (antiholeGraph 5) := by
  let p : Fin 5 → Fin 5 := fun i => ⟨(i.val*2)%5,by omega⟩
  have perm : ∀ i j, p i = p j → i = j := by decide
  have adj : ∀ i j, (cycleGraph 5).adj (p i) (p j) ↔ (antiholeGraph 5).adj i j := by
    simp only [antiholeGraph,complGraph,cycleGraph]
    decide
  obtain ⟨e,eq,edges⟩ := h
  exact ⟨fun i => e (p i),fun i j g => perm i j (eq _ _ g),fun i j =>
    (edges _ _).trans (adj i j)⟩

private theorem pathOfCycle {r : Nat} (hr : 3 ≤ r) (lt : r < k)
    (h : HasInduced G (cycleGraph k)) : HasInduced G (pathGraph r) := by
  obtain ⟨f,L⟩ := (cycle_iff (by omega)).mp h
  apply (path_iff hr).mpr
  refine ⟨f,?_⟩
  intro i j a b
  have t := L i j a (by omega)
  refine ⟨t.1,t.2.trans ⟨?_,?_⟩⟩
  · rintro (e|⟨_,_,e⟩)
    · exact .inl e
    · omega
  · rintro (e|⟨e,_⟩)
    · exact .inl e
    · cases e

/-- The same source conditions with h path vertices, to distinguish the two conventions. -/
def Source (G : SimpleGraph n) (h : Nat) : Prop :=
  IsBerge G ∧ ¬ HasInduced G (antiholeGraph 6) ∧
  (∀ k, k ≥ 8 → k % 2 = 0 →
    ¬ HasInduced G (cycleGraph k) ∧ ¬ HasInduced G (antiholeGraph k)) ∧
  ¬ HasInduced G (pathGraph h)

def AntiFree (G : SimpleGraph n) : Prop :=
  ∀ k, 5 ≤ k → ¬ HasInduced G (antiholeGraph k)

private theorem antiCuts :
    LocalCuts (complGraph G).adj ↔ AntiFree G := by
  rw [localCuts_iff (complGraph G).loopless]
  exact ⟨fun h k hk e => h k hk ((cycle_iff (by omega : 3 ≤ k)).mp (complement_iff.mp e)),
    fun h k hk e => h k hk (complement_iff.mpr ((cycle_iff (by omega : 3 ≤ k)).mpr e))⟩

private theorem sourceAnti {h : Nat} (s : Source G h) : AntiFree G := by
  intro k hk
  by_cases odd : k%2 = 1
  · exact (s.1 k hk odd).2
  by_cases e : k=6
  · subst k
    exact s.2.1
  exact (s.2.2.1 k (by omega) (by omega)).2

private theorem ofAnti {h : Nat} (h6 : h=6 ∨ h=7) (a : AntiFree G)
    (p : ¬ HasInduced G (pathGraph h))
    (q : h=7 → ¬ HasInduced G (cycleGraph 7)) : Source G h := by
  have no (k : Nat) (hk : 5 ≤ k) (ne : k ≠ 6) :
      ¬ HasInduced G (cycleGraph k) := by
    intro e
    by_cases t : k=5
    · subst k
      exact a 5 (by decide) (fiveAnti e)
    by_cases u : h=k
    · have k7 : k=7 := by omega
      rw [k7] at e
      exact q (by omega) e
    exact p (pathOfCycle (by omega) (by omega) e)
  exact ⟨fun k hk hodd => ⟨no k hk (by omega), a k hk⟩, a 6 (by decide),
    fun k _ _ => ⟨no k (by omega) (by omega),a k (by omega)⟩,p⟩

/-- The convention of statement PR 259714: P₆ has six vertices. -/
theorem classification (G : SimpleGraph n) :
    IsMO104833 G ↔ LocalCuts (complGraph G).adj ∧ EndTest G.adj 4 := by
  rw [antiCuts, fourTest, ←path_iff (by decide : 3 ≤ 6)]
  constructor
  · intro s
    exact ⟨sourceAnti (h:=6) s,s.2.2.2⟩
  · rintro ⟨a,p⟩
    exact ofAnti (h:=6) (Or.inl rfl) a p (by intro h; omega)

/-- The literal reading of "length 6": six edges and seven vertices. -/
theorem classificationSixEdges (G : SimpleGraph n) :
    Source G 7 ↔ LocalCuts (complGraph G).adj ∧ EndTest G.adj 5 := by
  rw [antiCuts, fiveTest, ←path_iff (by decide : 3 ≤ 7), ←cycle_iff (by decide : 3 ≤ 7)]
  constructor
  · intro s
    exact ⟨sourceAnti s,s.2.2.2,(s.1 7 (by decide) (by decide)).1⟩
  · rintro ⟨a,p,q⟩
    exact ofAnti (Or.inr rfl) a p (fun _ => q)


/-- Exactly the first conjunct of the pending statement in PR 259714. -/
theorem prCharacterization : ∀ {n : Nat} (G : SimpleGraph n),
      IsMO104833 G ↔
        ¬ HasInduced G (pathGraph 6) ∧
        ¬ HasInduced G (cycleGraph 5) ∧
        (∀ k, k ≥ 6 → ¬ HasInduced G (antiholeGraph k)) := by
  intro n G
  constructor
  · intro s
    exact ⟨s.2.2.2,(s.1 5 (by decide) (by decide)).1,
      fun k hk => sourceAnti (h:=6) s k (by omega)⟩
  · rintro ⟨p,c,a⟩
    refine ofAnti (h:=6) (Or.inl rfl) ?_ p (by intro h; omega)
    intro k hk
    by_cases h : k=5
    · subst k
      intro e
      have h' := fiveAnti (G:=complGraph G) (complement_iff.mp e)
      have h'' := (complement_iff (H:=cycleGraph 5)).mp h'
      obtain ⟨f,inj,edges⟩ := h''
      apply c
      refine ⟨f,inj,?_⟩
      intro i j
      rw [← edges]
      change G.adj (f i) (f j) ↔ (f i ≠ f j ∧ ¬(f i ≠ f j ∧ ¬ G.adj (f i) (f j)))
      exact ⟨fun t => ⟨fun eq => G.loopless _ (by rwa [eq] at t),fun e => e.2 t⟩,
        fun t => Classical.byContradiction (fun e => t.2 ⟨t.1,e⟩)⟩
    exact a k (by omega)

end LocalClassification

#print axioms LocalClassification.classification
#print axioms LocalClassification.classificationSixEdges
#print axioms LocalClassification.prCharacterization
