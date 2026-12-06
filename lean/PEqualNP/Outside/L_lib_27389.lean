import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_27389.Chk

noncomputable section

def neg (l : Nat) : Nat :=
  match Nat.beq (Nat.mod l (nat_lit 2)) (nat_lit 0) with
  | true => Nat.add l (nat_lit 1)
  | false => Nat.sub l (nat_lit 1)

def bit (T l : Nat) : Bool := Nat.beq (Nat.land (Nat.shiftRight T l) (nat_lit 1)) (nat_lit 1)

def setBit (T u : Nat) : Nat := Nat.lor T (Nat.shiftLeft (nat_lit 1) u)

theorem bit_eq_testBit (T l : Nat) : bit T l = T.testBit l := by
  have h : Nat.land (Nat.shiftRight T l) 1 = (T >>> l) % 2 := Nat.and_one_is_mod _
  unfold bit
  rw [h, Nat.testBit_eq_decide_div_mod_eq, Nat.shiftRight_eq_div_pow, Bool.eq_iff_iff,
    decide_eq_true_eq]
  exact ⟨Nat.eq_of_beq_eq_true, fun h => h ▸ Nat.beq_refl _⟩

theorem bit_setBit (T u l : Nat) : bit (setBit T u) l = (bit T l || decide (u = l)) := by
  have h : setBit T u = T ||| (1 <<< u) := rfl
  rw [h, bit_eq_testBit, bit_eq_testBit, Nat.testBit_or, Nat.one_shiftLeft, Nat.testBit_two_pow]

def litVal (a : Nat → Bool) (l : Nat) : Bool := a (l / 2) == (l % 2 == 0)

def ClauseSat (a : Nat → Bool) (c : List Nat) : Prop := ∃ l ∈ c, litVal a l = true

def FormulaSat (F : List (List Nat)) : Prop := ∃ a : Nat → Bool, ∀ c ∈ F, ClauseSat a c

theorem litVal_neg (a : Nat → Bool) (l : Nat) : litVal a (neg l) = !litVal a l := by
  have hn : neg l = if l % 2 = 0 then l + 1 else l - 1 := by
    unfold neg
    cases hb : Nat.beq (Nat.mod l 2) 0 with
    | false =>
      have h1 : ¬ (l % 2 = 0) := Nat.ne_of_beq_eq_false hb
      rw [ite_eq_right_of_eq_false _ _ (eq_false h1)]; rfl
    | true =>
      have h1 : l % 2 = 0 := Nat.eq_of_beq_eq_true hb
      rw [ite_eq_left_of_eq_true _ _ (eq_true h1)]
  rw [hn]
  unfold litVal
  by_cases h : l % 2 = 0
  · have h1 : (l + 1) / 2 = l / 2 := by omega
    have h2 : (l + 1) % 2 = 1 := by omega
    rw [ite_eq_left_of_eq_true _ _ (eq_true h), h1, h2, h]
    cases a (l / 2) <;> rfl
  · have h1 : (l - 1) / 2 = l / 2 := by omega
    have h2 : (l - 1) % 2 = 0 := by omega
    have h3 : l % 2 = 1 := by omega
    rw [ite_eq_right_of_eq_false _ _ (eq_false h), h1, h2, h3]
    cases a (l / 2) <;> rfl

inductive Trie where
  | nil : Trie
  | node (v : Option Nat) (l r : Trie) : Trie

namespace Trie

def get (t : Trie) : Nat → Option Nat :=
  Trie.rec (motive := fun _ => Nat → Option Nat) (fun _ => none)
    (fun v _ _ ihl ihr k =>
      Bool.rec
        (Bool.rec (ihr (Nat.sub (Nat.div k (nat_lit 2)) (nat_lit 1))) (ihl (Nat.div k (nat_lit 2)))
          (Nat.beq (Nat.mod k (nat_lit 2)) (nat_lit 1)))
        v (Nat.beq k (nat_lit 0))) t

def root (t : Trie) : Option Nat := Trie.rec (motive := fun _ => Option Nat) none (fun v _ _ _ _ => v) t
def left (t : Trie) : Trie := Trie.rec (motive := fun _ => Trie) .nil (fun _ l _ _ _ => l) t
def right (t : Trie) : Trie := Trie.rec (motive := fun _ => Trie) .nil (fun _ _ r _ _ => r) t

def set (fuel : Nat) : Trie → Nat → Option Nat → Trie :=
  Nat.rec (motive := fun _ => Trie → Nat → Option Nat → Trie) (fun t _ _ => t)
    (fun _ ih t k o =>
      Bool.rec
        (Bool.rec (.node t.root t.left (ih t.right (Nat.sub (Nat.div k (nat_lit 2)) (nat_lit 1)) o))
          (.node t.root (ih t.left (Nat.div k (nat_lit 2)) o) t.right)
          (Nat.beq (Nat.mod k (nat_lit 2)) (nat_lit 1)))
        (.node o t.left t.right) (Nat.beq k (nat_lit 0))) fuel

def All (P : Nat → Prop) : Trie → Prop
  | .nil => True
  | .node v l r => (∀ c, v = some c → P c) ∧ All P l ∧ All P r

theorem All.get {P : Nat → Prop} :
    ∀ {t : Trie} {k : Nat} {c : Nat}, All P t → t.get k = some c → P c
  | .nil, _, _, _, h => by simp [Trie.get] at h
  | .node v l r, k, c, ⟨hv, hl, hr⟩, h => by
    change Bool.rec (Bool.rec (r.get _) (l.get _) _) v _ = some c at h
    cases h0 : Nat.beq k 0
    · rw [h0] at h
      cases h1 : Nat.beq (Nat.mod k 2) 1
      · rw [h1] at h; exact All.get hr h
      · rw [h1] at h; exact All.get hl h
    · rw [h0] at h; exact hv c h

theorem All.root {P : Nat → Prop} {t : Trie} (h : All P t) :
    ∀ c, t.root = some c → P c := by
  cases t with
  | nil => intro c hc; cases hc
  | node v l r => exact h.1

theorem All.left {P : Nat → Prop} {t : Trie} (h : All P t) : All P t.left := by
  cases t with
  | nil => trivial
  | node v l r => exact h.2.1

theorem All.right {P : Nat → Prop} {t : Trie} (h : All P t) : All P t.right := by
  cases t with
  | nil => trivial
  | node v l r => exact h.2.2

theorem All.set {P : Nat → Prop} :
    ∀ (fuel : Nat) {t : Trie} (k : Nat) {o : Option Nat},
      All P t → (∀ c, o = some c → P c) → All P (Trie.set fuel t k o)
  | 0, _, _, _, ht, _ => ht
  | fuel + 1, t, k, o, ht, ho => by
    change All P (Bool.rec (Bool.rec (.node t.root t.left (Trie.set fuel t.right _ o))
      (.node t.root (Trie.set fuel t.left _ o) t.right) _) (.node o t.left t.right) _)
    cases h0 : Nat.beq k 0
    · cases h1 : Nat.beq (Nat.mod k 2) 1
      · exact ⟨ht.root, ht.left, All.set fuel _ ht.right ho⟩
      · exact ⟨ht.root, All.set fuel _ ht.left ho, ht.right⟩
    · exact ⟨ho, ht.left, ht.right⟩

end Trie

theorem bit_land (x y l : Nat) : bit (Nat.land x y) l = (bit x l && bit y l) := by
  rw [bit_eq_testBit, bit_eq_testBit, bit_eq_testBit]
  exact Nat.testBit_and x y l

theorem bit_xor (x y l : Nat) : bit (Nat.xor x y) l = (bit x l ^^ bit y l) := by
  rw [bit_eq_testBit, bit_eq_testBit, bit_eq_testBit]
  exact Nat.testBit_xor x y l

theorem bit_zero (l : Nat) : bit 0 l = false := by
  rw [bit_eq_testBit]; exact Nat.zero_testBit l

theorem bit_pow (u l : Nat) : bit (Nat.shiftLeft 1 u) l = decide (u = l) := by
  have h : Nat.shiftLeft 1 u = 1 <<< u := rfl
  rw [bit_eq_testBit, h, Nat.one_shiftLeft, Nat.testBit_two_pow]

def mask : List Nat → Nat
  | [] => 0
  | l :: ls => setBit (mask ls) l

theorem bit_mask : ∀ (c : List Nat) (l : Nat), bit (mask c) l = true ↔ l ∈ c
  | [], l => by simp [mask, bit_zero]
  | x :: xs, l => by
    rw [mask, bit_setBit, Bool.or_eq_true, bit_mask xs l, decide_eq_true_eq, List.mem_cons]
    exact ⟨fun h => h.elim Or.inr (fun h => Or.inl h.symm),
      fun h => h.elim (fun h => Or.inr h.symm) Or.inl⟩

abbrev Cont := Trie → Nat → Bool → Nat → Nat → Nat → Bool

def stepRead (k : Cont) (db : Trie) (id C F P x : Nat) : Bool :=
  Bool.rec
    (Bool.rec (k db id false (setBit C x) F P) (k db id true C C 0) (Nat.beq x (nat_lit 0)))
    (k db (Nat.succ x) false C F P)
    (Nat.beq id (nat_lit 0))

def stepUnit (k : Cont) (db : Trie) (id C F P x : Nat) : Bool :=
  Bool.rec false (k db id true C (setBit F (neg x)) 0) (Nat.beq P (Nat.shiftLeft (nat_lit 1) x))

def stepClause (k : Cont) (db : Trie) (id C F D : Nat) : Bool :=
  Bool.rec (k db id true C F (Nat.xor D (Nat.land D F)))
    (Bool.rec (k (db.set 64 (Nat.sub id (nat_lit 1)) (some C)) 0 false 0 0 0) true
      (Nat.beq C (nat_lit 0)))
    (Nat.beq (Nat.xor D (Nat.land D F)) (nat_lit 0))

def stepHint (k : Cont) (db : Trie) (id C F x : Nat) : Bool :=
  Option.rec false (stepClause k db id C F) (db.get x)

def tokenStep (k : Cont) (x : Nat) : Cont := fun db id mode C F P =>
  Bool.rec (stepRead k db id C F P x)
    (Bool.rec (stepUnit k db id C F P x) (stepHint k db id C F x) (Nat.beq P (nat_lit 0)))
    mode

def stop : Cont := fun _ _ _ _ _ _ => false

def runS (e : Cont) (toks : List Nat) : Cont :=
  List.rec (motive := fun _ => Cont) e (fun x _ k => tokenStep k x) toks

def runWord (W M fuel w : Nat) (k : Cont) : Cont :=
  Nat.rec (motive := fun _ => Nat → Cont) (fun _ => k)
    (fun _ ih w =>
      Bool.rec (tokenStep (ih (Nat.shiftRight w W)) (Nat.land w M)) k (Nat.beq w (nat_lit 1)))
    fuel w

def fuelW : Nat := 1024

def runW (e : Cont) (W : Nat) (words : List Nat) : Cont :=
  List.rec (motive := fun _ => Cont) e
    (fun w _ k => runWord W (Nat.sub (Nat.shiftLeft (nat_lit 1) W) (nat_lit 1)) fuelW w k) words

def entryIn (db : Trie) (e : List Nat) : Bool :=
  List.rec (motive := fun _ => Bool) false
    (fun q lits _ =>
      Option.rec false (fun D => Nat.beq D (mask lits)) (db.get (Nat.sub q (nat_lit 1)))) e

def verify (B : List (List Nat)) : Cont := fun db _ _ _ _ _ =>
  List.rec (motive := fun _ => Bool) true (fun e _ ih => Bool.rec false ih (entryIn db e)) B

def loadF : List (List Nat) → List Nat → Trie → Trie
  | [], _, t => t
  | _ :: _, [], t => t
  | c :: cs, q :: qs, t =>
    loadF cs qs (Bool.rec (t.set 64 (Nat.sub q 1) (some (mask c))) t (Nat.beq q 0))

def loadB : List (List Nat) → Trie → Trie
  | [], t => t
  | [] :: es, t => loadB es t
  | (q :: lits) :: es, t => loadB es (t.set 64 (Nat.sub q 1) (some (mask lits)))

def check (F : List (List Nat)) (fk : List Nat) (toks : List Nat) : Bool :=
  runS stop toks (loadF F fk .nil) 0 false 0 0 0

def checkW (F : List (List Nat)) (fk : List Nat) (W : Nat) (words : List Nat) : Bool :=
  runW stop W words (loadF F fk .nil) 0 false 0 0 0

def checkFirst (F : List (List Nat)) (fk : List Nat) (W : Nat) (words : List Nat)
    (B : List (List Nat)) : Bool :=
  runW (verify B) W words (loadF F fk .nil) 0 false 0 0 0

def checkSeg (B : List (List Nat)) (W : Nat) (words : List Nat) (B' : List (List Nat)) : Bool :=
  runW (verify B') W words (loadB B .nil) 0 false 0 0 0

def checkLast (B : List (List Nat)) (W : Nat) (words : List Nat) : Bool :=
  runW stop W words (loadB B .nil) 0 false 0 0 0

section Soundness

variable (a : Nat → Bool)

def MaskSat (m : Nat) : Prop := ∃ l, bit m l = true ∧ litVal a l = true

def BitsFalse (F : Nat) : Prop := ∀ l, bit F l = true → litVal a l = false

def EntriesSat (B : List (List Nat)) : Prop := ∀ e ∈ B, ClauseSat a e.tail

def HintInv (C F P : Nat) : Prop :=
  (∀ x, bit C x = true → litVal a x = false) →
    BitsFalse a F ∧ (P = 0 ∨ ∃ w, bit P w = true ∧ litVal a w = true)

theorem witness_U {F D : Nat} (hF : BitsFalse a F) (hD : MaskSat a D) :
    ∃ w, bit (Nat.xor D (Nat.land D F)) w = true ∧ litVal a w = true := by
  obtain ⟨w, hwD, hwv⟩ := hD
  have hwF : bit F w = false := by
    cases hb : bit F w
    · rfl
    · rw [hF w hb] at hwv; exact absurd hwv (by simp)
  exact ⟨w, by rw [bit_xor, bit_land, hwD, hwF]; rfl, hwv⟩

def Good (Q : Prop) (k : Cont) : Prop :=
  ∀ db id mode C F P, db.All (MaskSat a) → (mode = true → HintInv a C F P) →
    k db id mode C F P = true → Q

theorem stop_good (Q : Prop) : Good a Q stop := by
  intro _ _ _ _ _ _ _ _ h
  exact absurd h (by simp [stop])

theorem tokenStep_good {Q : Prop} {k : Cont} (hk : Good a Q k) (x : Nat) :
    Good a Q (tokenStep k x) := by
  intro db id mode C F P hdb hinv h
  change Bool.rec (stepRead k db id C F P x)
    (Bool.rec (stepUnit k db id C F P x) (stepHint k db id C F x) (Nat.beq P 0)) mode = true at h
  cases mode with
  | false =>
    change Bool.rec
      (Bool.rec (k db id false (setBit C x) F P) (k db id true C C 0) (Nat.beq x 0))
      (k db (Nat.succ x) false C F P) (Nat.beq id 0) = true at h
    cases hi : Nat.beq id 0
    · rw [hi] at h
      cases hx : Nat.beq x 0
      · rw [hx] at h
        exact hk db id false _ F P hdb (by simp) h
      · rw [hx] at h
        exact hk db id true C C 0 hdb (fun _ hC => ⟨hC, Or.inl rfl⟩) h
    · rw [hi] at h
      exact hk db _ false C F P hdb (by simp) h
  | true =>
    have hinv := hinv rfl
    cases hP : Nat.beq P 0
    ·
      rw [hP] at h
      change Bool.rec false (k db id true C (setBit F (neg x)) 0)
        (Nat.beq P (Nat.shiftLeft 1 x)) = true at h
      cases hu : Nat.beq P (Nat.shiftLeft 1 x)
      · rw [hu] at h; exact absurd h (by simp)
      · rw [hu] at h
        refine hk db id true C _ 0 hdb (fun _ hC => ⟨?_, Or.inl rfl⟩) h
        obtain ⟨hF, hPw⟩ := hinv hC
        rcases hPw with hP0 | ⟨w, hw, hwv⟩
        · rw [hP0] at hP; exact absurd hP (by simp)
        · rw [Nat.eq_of_beq_eq_true hu, bit_pow, decide_eq_true_eq] at hw
          subst hw
          intro l hl
          rw [bit_setBit, Bool.or_eq_true, decide_eq_true_eq] at hl
          rcases hl with hl | rfl
          · exact hF l hl
          · rw [litVal_neg, hwv]; rfl
    ·
      rw [hP] at h
      change Option.rec false (stepClause k db id C F) (db.get x) = true at h
      cases hg : db.get x with
      | none => rw [hg] at h; exact absurd h (by simp)
      | some D =>
        rw [hg] at h
        have hD : MaskSat a D := Trie.All.get hdb hg
        change Bool.rec (k db id true C F (Nat.xor D (Nat.land D F)))
          (Bool.rec (k (db.set 64 (Nat.sub id 1) (some C)) 0 false 0 0 0) true
            (Nat.beq C 0))
          (Nat.beq (Nat.xor D (Nat.land D F)) 0) = true at h
        cases hU : Nat.beq (Nat.xor D (Nat.land D F)) 0
        · rw [hU] at h
          refine hk db id true C F _ hdb (fun _ hC => ⟨(hinv hC).1, Or.inr ?_⟩) h
          exact witness_U a (hinv hC).1 hD
        · rw [hU] at h

          have hCsat : MaskSat a C := by
            apply Classical.byContradiction
            intro hn
            have hC : ∀ y, bit C y = true → litVal a y = false := by
              intro y hy
              cases hv : litVal a y
              · rfl
              · exact absurd ⟨y, hy, hv⟩ hn
            obtain ⟨w, hw, _⟩ := witness_U a (hinv hC).1 hD
            rw [Nat.eq_of_beq_eq_true hU, bit_zero] at hw
            exact absurd hw (by simp)
          cases hC0 : Nat.beq C 0
          · rw [hC0] at h
            exact hk _ _ false 0 0 0
              (Trie.All.set 64 _ hdb (fun c hc => by cases hc; exact hCsat)) (by simp) h
          · obtain ⟨w, hw, _⟩ := hCsat
            rw [Nat.eq_of_beq_eq_true hC0, bit_zero] at hw
            exact absurd hw (by simp)

theorem runS_good {Q : Prop} {e : Cont} (he : Good a Q e) :
    ∀ toks : List Nat, Good a Q (runS e toks)
  | [] => he
  | x :: xs => tokenStep_good a (runS_good he xs) x

theorem runWord_good {Q : Prop} (W M : Nat) {k : Cont} (hk : Good a Q k) :
    ∀ fuel w, Good a Q (runWord W M fuel w k)
  | 0, _ => hk
  | fuel + 1, w => by
    change Good a Q (Bool.rec (tokenStep (runWord W M fuel (Nat.shiftRight w W) k)
      (Nat.land w M)) k (Nat.beq w 1))
    cases Nat.beq w 1
    · exact tokenStep_good a (runWord_good W M hk fuel _) _
    · exact hk

theorem runW_good {Q : Prop} {e : Cont} (he : Good a Q e) (W : Nat) :
    ∀ words : List Nat, Good a Q (runW e W words)
  | [] => he
  | w :: ws => by
    have h := runWord_good a W (Nat.sub (Nat.shiftLeft 1 W) 1) (runW_good he W ws) fuelW w
    exact h

theorem clauseSat_of_maskSat {c : List Nat} (h : MaskSat a (mask c)) : ClauseSat a c := by
  obtain ⟨l, hl, hv⟩ := h
  exact ⟨l, (bit_mask c l).mp hl, hv⟩

theorem maskSat_of_clauseSat {c : List Nat} (h : ClauseSat a c) : MaskSat a (mask c) := by
  obtain ⟨l, hl, hv⟩ := h
  exact ⟨l, (bit_mask c l).mpr hl, hv⟩

theorem verify_good (B : List (List Nat)) : Good a (EntriesSat a B) (verify B) := by
  intro db _ _ _ _ _ hdb _ h
  induction B with
  | nil => intro e he; simp at he
  | cons e es ih =>
    change Bool.rec false (List.rec (motive := fun _ => Bool) true
      (fun e _ ih => Bool.rec false ih (entryIn db e)) es) (entryIn db e) = true at h
    cases he : entryIn db e
    · rw [he] at h; exact absurd h (by simp)
    · rw [he] at h
      intro e' he'
      rcases List.mem_cons.mp he' with rfl | he'
      · cases e' with
        | nil => simp [entryIn] at he
        | cons q lits =>
          change Option.rec false (fun D => Nat.beq D (mask lits)) (db.get (Nat.sub q 1)) = true
            at he
          cases hg : db.get (Nat.sub q 1) with
          | none => rw [hg] at he; exact absurd he (by simp)
          | some D =>
            rw [hg] at he
            have hD := Trie.All.get hdb hg
            rw [Nat.eq_of_beq_eq_true he] at hD
            exact clauseSat_of_maskSat a hD
      · exact ih h e' he'

theorem loadF_all : ∀ (F : List (List Nat)) (fk : List Nat) {t : Trie}, t.All (MaskSat a) →
    (∀ c ∈ F, ClauseSat a c) → (loadF F fk t).All (MaskSat a)
  | [], _, _, ht, _ => ht
  | _ :: _, [], _, ht, _ => ht
  | c :: cs, q :: qs, t, ht, hF => by
    unfold loadF
    apply loadF_all cs qs _ (fun c' hc' => hF c' (List.mem_cons_of_mem _ hc'))
    cases Nat.beq q 0
    · exact Trie.All.set 64 _ ht (fun c' hc' => by
        cases hc'; exact maskSat_of_clauseSat a (hF c List.mem_cons_self))
    · exact ht

theorem loadB_all : ∀ (B : List (List Nat)) {t : Trie}, t.All (MaskSat a) →
    EntriesSat a B → (loadB B t).All (MaskSat a)
  | [], _, ht, _ => ht
  | [] :: es, _, ht, hB => loadB_all es ht (fun e he => hB e (List.mem_cons_of_mem _ he))
  | (q :: lits) :: es, t, ht, hB => by
    unfold loadB
    apply loadB_all es _ (fun e he => hB e (List.mem_cons_of_mem _ he))
    exact Trie.All.set 64 _ ht (fun c' hc' => by
      cases hc'; exact maskSat_of_clauseSat a (hB _ List.mem_cons_self))

end Soundness

theorem check_sound (F : List (List Nat)) (fk toks : List Nat) (h : check F fk toks = true) :
    ¬ FormulaSat F := by
  rintro ⟨a, ha⟩
  exact runS_good a (stop_good a False) toks _ _ false 0 0 0
    (loadF_all a F fk (t := .nil) trivial ha) (by simp) h

theorem checkW_sound (F : List (List Nat)) (fk : List Nat) (W : Nat) (words : List Nat)
    (h : checkW F fk W words = true) : ¬ FormulaSat F := by
  rintro ⟨a, ha⟩
  exact runW_good a (stop_good a False) W words _ _ false 0 0 0
    (loadF_all a F fk (t := .nil) trivial ha) (by simp) h

theorem checkFirst_sound (F : List (List Nat)) (fk : List Nat) (W : Nat) (words : List Nat)
    (B : List (List Nat)) (h : checkFirst F fk W words B = true) :
    ∀ a, (∀ c ∈ F, ClauseSat a c) → EntriesSat a B := fun a ha =>
  runW_good a (verify_good a B) W words _ _ false 0 0 0
    (loadF_all a F fk (t := .nil) trivial ha) (by simp) h

theorem checkSeg_sound (B : List (List Nat)) (W : Nat) (words : List Nat) (B' : List (List Nat))
    (h : checkSeg B W words B' = true) : ∀ a, EntriesSat a B → EntriesSat a B' := fun a hB =>
  runW_good a (verify_good a B') W words _ _ false 0 0 0
    (loadB_all a B (t := .nil) trivial hB) (by simp) h

theorem checkLast_sound (B : List (List Nat)) (W : Nat) (words : List Nat)
    (h : checkLast B W words = true) : ∀ a, EntriesSat a B → False := fun a hB =>
  runW_good a (stop_good a False) W words _ _ false 0 0 0
    (loadB_all a B (t := .nil) trivial hB) (by simp) h

def unpackWord (W M fuel w : Nat) (rest : List Nat) : List Nat :=
  Nat.rec (motive := fun _ => Nat → List Nat) (fun _ => rest)
    (fun _ ih w => Bool.rec (Nat.land w M :: ih (Nat.shiftRight w W)) rest (Nat.beq w (nat_lit 1)))
    fuel w

def unpack (W : Nat) (words : List Nat) : List Nat :=
  List.rec (motive := fun _ => List Nat) []
    (fun w _ ih => unpackWord W (Nat.sub (Nat.shiftLeft (nat_lit 1) W) (nat_lit 1)) 1024 w ih)
    words

def decodeF (toks : List Nat) : List (List Nat) :=
  List.rec (motive := fun _ => List (List Nat)) []
    (fun x _ acc =>
      Bool.rec (List.rec (motive := fun _ => List (List Nat)) [[x]] (fun c cs _ => (x :: c) :: cs) acc)
        ([] :: acc) (Nat.beq x (nat_lit 0)))
    toks

end

end PEqualNP.Outside.L_lib_27389.Chk

namespace PEqualNP.Outside.L_lib_27389
open PEqualNP.Outside.L_lib_27389.Chk

def cnfC (k n : ℕ) (E : List (ℕ × ℕ)) : List (List ℕ) :=
  (List.range n).map (fun v => (List.range k).map (fun c => 2 * (k * v + c + 1))) ++
  E.flatMap (fun e => (List.range k).map (fun c => [2 * (k * e.1 + c + 1) + 1, 2 * (k * e.2 + c + 1) + 1]))

open Classical in
theorem col_sat (k n : ℕ) (hk : 0 < k) (E : List (ℕ × ℕ)) (col : ℕ → Fin k)
    (h : ∀ e ∈ E, col e.1 ≠ col e.2) : FormulaSat (cnfC k n E) := by
  let a : ℕ → Bool := fun x => decide (1 ≤ x ∧ ((col ((x - 1) / k)) : ℕ) = (x - 1) % k)
  have av : ∀ v c, c < k → (a (k * v + c + 1) = true ↔ ((col v) : ℕ) = c) := by
    intro v c hc
    have h1 : (k * v + c + 1 - 1) / k = v := by
      rw [show k * v + c + 1 - 1 = c + k * v by omega, Nat.add_mul_div_left _ _ hk, Nat.div_eq_of_lt hc]; simp
    have h2 : (k * v + c + 1 - 1) % k = c := by
      rw [show k * v + c + 1 - 1 = c + k * v by omega, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hc]
    simp only [a, h1, h2, decide_eq_true_eq]; omega
  have lp : ∀ x, litVal a (2 * x) = a x := by
    intro x; unfold litVal; rw [show 2 * x / 2 = x by omega, show 2 * x % 2 = 0 by omega]; simp
  have ln : ∀ x, litVal a (2 * x + 1) = !a x := by
    intro x; unfold litVal; rw [show (2 * x + 1) / 2 = x by omega, show (2 * x + 1) % 2 = 1 by omega]
    cases a x <;> rfl
  refine ⟨a, ?_⟩
  intro cl hcl
  simp only [cnfC, List.mem_append, List.mem_map, List.mem_range, List.mem_flatMap] at hcl
  rcases hcl with ⟨v, _, rfl⟩ | ⟨e, he, c, hc, rfl⟩
  · refine ⟨2 * (k * v + (col v : ℕ) + 1), List.mem_map.2 ⟨_, List.mem_range.2 (col v).isLt, rfl⟩, ?_⟩
    rw [lp, av _ _ (col v).isLt]
  · by_cases h1 : ((col e.1) : ℕ) = c
    · have h2 : ((col e.2) : ℕ) ≠ c := fun h2 => h e he (Fin.ext (h1.trans h2.symm))
      have hf : a (k * e.2 + c + 1) = false := by
        cases hh : a (k * e.2 + c + 1)
        · rfl
        · exact absurd ((av _ _ hc).1 hh) h2
      refine ⟨_, List.mem_cons_of_mem _ (List.mem_singleton_self _), ?_⟩
      rw [ln, hf]; rfl
    · have hf : a (k * e.1 + c + 1) = false := by
        cases hh : a (k * e.1 + c + 1)
        · rfl
        · exact absurd ((av _ _ hc).1 hh) h1
      refine ⟨_, List.mem_cons_self .., ?_⟩
      rw [ln, hf]; rfl

def E0 : List (ℕ × ℕ) := [(0, 1), (0, 13), (0, 14), (0, 18), (1, 3), (1, 6), (1, 10), (2, 3), (2, 19), (2, 29), (2, 31), (3, 22), (3, 26), (3, 28), (4, 6), (4, 9), (4, 12), (5, 21), (5, 22), (5, 29), (5, 31), (6, 18), (6, 25), (6, 27), (7, 20), (7, 24), (7, 28), (7, 30), (8, 13), (8, 14), (8, 15), (8, 24), (8, 28), (9, 20), (9, 27), (9, 30), (10, 11), (10, 16), (10, 17), (10, 26), (10, 29), (11, 21), (11, 25), (11, 31), (12, 14), (12, 28), (12, 30), (12, 31), (13, 20), (13, 27), (14, 27), (15, 16), (15, 17), (15, 19), (15, 25), (15, 29), (16, 21), (17, 18), (17, 23), (18, 20), (18, 24), (19, 21), (19, 22), (22, 23), (22, 25), (23, 26), (23, 29), (24, 27), (25, 28), (27, 31)]

def fk : List ℕ := [1,  2,  3,  4,  5,  6,  7,  8,  9,  10,  11,  12,  13,  14,  15,  16,  17,  18,  19,  20,  21,  22,  23,  24,  25,  26,  27,  28,  29,  30,  31,  32,  33,  34,  35,  36,  37,  38,  39,  40,  41,  42,  43,  44,  45,  46,  47,  48,  49,  50,  51,  52,  53,  54,  55,  56,  57,  58,  59,  60,  61,  62,  63,  64,  65,  66,  67,  68,  69,  70,  71,  72,  73,  74,  75,  76,  77,  78,  79,  80,  81,  82,  83,  84,  85,  86,  87,  88,  89,  90,  91,  92,  93,  94,  95,  96,  97,  98,  99,  100,  101,  102,  103,  104,  105,  106,  107,  108,  109,  110,  111,  112,  113,  114,  115,  116,  117,  118,  119,  120,  121,  122,  123,  124,  125,  126,  127,  128,  129,  130,  131,  132,  133,  134,  135,  136,  137,  138,  139,  140,  141,  142,  143,  144,  145,  146,  147,  148,  149,  150,  151,  152,  153,  154,  155,  156,  157,  158,  159,  160,  161,  162,  163,  164,  165,  166,  167,  168,  169,  170,  171,  172,  173,  174,  175,  176,  177,  178,  179,  180,  181,  182,  183,  184,  185,  186,  187,  188,  189,  190,  191,  192,  193,  194,  195,  196,  197,  198,  199,  200,  201,  202,  203,  204,  205,  206,  207,  208,  209,  210,  211,  212,  213,  214,  215,  216,  217,  218,  219,  220,  221,  222,  223,  224,  225,  226,  227,  228,  229,  230,  231,  232,  233,  234,  235,  236,  237,  238,  239,  240,  241,  242]

def words : List ℕ := [
  0x118af70976d30072f72b81eb7aaaba700ba944b362caf1ebb8bb9723c092e0739832d687a147fb2540db7aa51234a0c02004d517dd2052a1cf5701273f895ea53b43b87a61b3170a5656f5f1b4aae1c2606aded29639a19999e2b310722440b0c01478d0b33400a4397a21aa1e48e178de6b01db33c1002ab479f440f35092c140317f63fce9de291df1943134049a34fafa9f1b57900c18b220c4baa4d51b61e1c04bb8b1f4f3c0939837a14b9727d692e072d6b921897d67fd30094734e3a301af81db13bb3e30e02a14511361340b57991df3fce00c18b17f60c4dab4b50b81e1a04bb8b1f4f3c093b847c14b7717b682c072f6c941897d67fd372ce93e93986a41ba7661d4b280631702b31072271ccae1c0c016a11ad480b2d6dbe1603600f1535abec5dc227620e0298195fc6113c9b9fb21d460bb1986992458c0932134049a34fafa9f1b57919439de200c18b3fce1ebb8bb7713c092c073b842f697c147fb2540db9ab53244c0c04004b507bd103291af66e12398651b300a572704e302a06ce1581d785ca7413661077c065ba5e0f5dc298199de279dc8a1689f78779638f3e0a9b9f839c418d460b45ce61c7439a255e49a300c1b5790f5dbf5fba7413641079d967ca84158153200577db2357008982626024f7692e077c14316d7fb29618540d7bd1957e53756e12340871603779280693e957b651b32765a41ba7f51d514c0c4ba733802d6e0722aa1c0c01ad480b2d1603194673cda21a6c11afee2b64a1e46bcf9c198e1799e08ddd15414fafa9f191e89b9f093269929f953e0a418d460b45ce49a3439a00c1b58779b2540d7e1451237b83020038097dd2052a3d4f70121e046f5f1b4a260653b43b87296600a7722a1c06f50f5fc05db97613621079d967ca84158354220575da2156861689ce8bf46590400a999e819b3f8c255e439a61c700c1b545ce147b687dd22c077012316d7fb26f5f9618540d260695ea53b42966a61ba5f6937d51743208377957a41b504a0c4da835812f6f0722ac1c0c01ab47092c73cd14036c11194669cea2f28c178fde17424fafa9f191e80b336b932b64afee9c199bf58bf46590400a3f8c439a819b61c7255e999e00c1b58945ceb2540d7e1453247d8404003a097bd103293d4f6e121e0471601d4b28063986276500a572502a1a06f6d59418701293e96f29a41b0200a7b70527580e977f5b7900a8725637067915835485ca22056610215663b986165c0f89e15fc3009b8a80646024f51583d885ca7613661075bf63b95c0f5fc39a199de279dc00988b806460f41a9fe3a3978c17420a8fe7419900b3a0903ee31063b967915c0f420a5fc64199b21db5f265c9821585d9a346781318038fde77db174288168be261c400b09d8680743e14f31a9fe3a1968c17400a91e8439a00b5a28e3ef2,
  0x10211400f3bc12200b181280f61c45fc09c19761399e075da86168b779b9f460b45a1bc1fbf5d89572205499d255521595dc5793a120211400f3bc12200b18577147d697fd32e0772122d6b7bb071609218500d280697eb55b52b67a81ba75e957e53753408332859a51d514c0c4fa9378231700320ae1c0801ad480b2d160315446fcb9e1a6811abec2762a1e46bcf98198e179de291df8de61937120211400f3b4bada5ef9b9f0d346d94a397420a418d460b45a1bc1fbf5d220525552159499d3f98c12200b18b8577b0500d7a1455257f8506003c097dd2052a394d70121a0473611f4c2a063b87296600a76e52261c025ed69618721295ea712aa61b0400a9b807285a0e937d577700a46e583302281581d783547413220579dc25588a1689de8e1791e5859da21a480ba196478d400a43799f441403195e874045a1bc1fbf3f7739173621593f988de6c12200b111400f61c15fba7813641075d763c8801585552405235788168bdf90178fe4839ca01a460ba3976791498e21595dc58de6773945a1bc1fbf3f87409f441403195e1736c12200b14311796a30077e142d6b7bb09218500d977f55767dd23608701233777361560e2a0695ea59b753b42966a61ba95e5ba61f524e0c4da835812f6f6fcb0320ac1c68110801abec27626b930b339819400a9da0438e480b479c821581796dd08555901724059be18fde23578816af498b430d2e21593f988de645a14bada5efbc1fbf3f8740c12200b119115e6a30077e142d6b7bb09218500d977f55767dd23608701233777361560e2a0695ea59b753b42966a61ba95e5ba61f524e0c4da82f6fac1cabec98199da0272f0320480b0801478d0b33400a6fcb4391681166106bbd65ba357b5e0f61c1781375d763c83f985dc5773945a14bada5efbc1fbf3f0d2eaf499be16dd090178fde881687408b438de6c12200b181191179b0500d7a1453247d8404003a097fd3072b394d72121a0471601d4b280655b53d882b6700a96e261e025e1063c867918015420a839c418d460b49a09c199bc365ba5e0f85d961c1781399e075da3f985dc5773945a1bc1fbf3fc12200b18711400a4391418d6610460b63c8459b801585d9781375da861665ba8957835477395e0f220510025dc53f9821590f3bb01db3f561c49c1999f19bce8b22b57949a3255e134000c122350e0214f5113c134000c1b3f59c460b82f7458c88163ef363b987568153b13b75385c0f20050e025fc6235a113c1340255e49a38b2261c49c1999f19bce00c1b314f5380e027413113c79d9b21d8415b1598153200577db2357839c8816460b87e0459e1340255e49a3b5798b2200c199f139100276130f3b79d9b01d8415b35a8354220575da2156819b8616440b89e1479f1340255e49a3b5798b2200c19bce083581337dac1c92,
  0x16e12540d71d253b1007d725004250c4fac4b50ba1e1a04b98a1d4eb7713a092c073d85316a007f4c382e1e360a3f8f418d6210460b67ca499d65ba84155e0f81d75dbf741379dc8a1687411403193389578354773917362205100245a1215c0f3e133d255b439a61c700bdb533511c044c0c1b4d4fac3809ba593d857e147b2a7d5e95ea53b43b87a61b2d6ea9671f4caa1c2a06aded29639a199da0272f0320480b0801478d0b33400a3f959e1aa1e48e1799e08ddd8616af49a3468b430d2e439a91e8734045a14bada5ef89572205215c255b00bdb5193300052a07257012540d6fd151b0007b7252022a1893d4976d6e12300771d22f6900947d722c5e1eb789b97238092e073d85316a00ba7f3a2c59a09c19480b9bc3478d5e0f400a5dbc3f9299e068116bcf8e178ddd86168b431803895717362205100245a1215c0f3ebc1fbf5915406dcd133d255b439a61c791e8c12200b573400a3f8c4193440b6a11499d69bc84155c0f83d85fc0761379dc8a1689421603194487568153753820050e0247a2235d113f133d255b439a61c72b6115406dcd00bfb5735962981926069da02930480b0a01458c09323ef29be18fde8816a3468b430d2e47a287562005235d255b00bfb52a19440a418d3f92460b6811499d6bbd84155e0f81d75dbf741379dc8a1689578354220545a1215cbc1fbf3f7739100287410f35133d255b439a61c7c12200b56c15401caf82ad6f36082e0735753173520dba1e55b5b98aa81b3a09a7f03d4fbe1f1e04bdadb7aaaba71b502d68398351b0337da5e9c12200937b4b1c3b0c4baa4f52b61e1e04b98a1d4ebb733a09300739832d687a147db1520d512302007fd3072b7212715e55b53d88a81b2f6fa5656f5f1b4aac1c2606a7f04daeafee2b64be1f9c19bda1999e29300521440b0a01498e0d34420a4196a01aa3e5ab479f44092c901714039be18fde1742881687da8b587413240577d8479c2354821581288577793a1937120211408de63f9821590f3bc12200b1280c4baa4f52b61e1e04b98a1d4e3a0939837a14bb737f6a30072d6b921895d57dd24dae1b4a2f6fac1cafeeab473d8897eba81ba56526062b649c19999e9be129300a010d34092ca7f0be1fbda1440b498e420a4196a01a9f44140317421937a3e590178fde881687da741377d8793a120211400f3b8b582405235421598de63f98479c821581288577c12200b1715e147d697fd32e0772122d6b7bb071609218500d280697eb55b52b67a81ba75e957e53753408332859a51d514c0c4fa931700320ae1c0801ad480b2d160315446fcb9e1a6811a1e46bcf8e1791df8a16a5ef4badabec87e02762bc1f9819bfa29b9f460ba397498e0d34420a419064109dc46dbe67bb377c600f89db5fc0761375d763c8459b3f985dc58de61937793a12,
  0x19b152c99c275bf63b9440b08015c0f6791498e0d34617c420a36083f3d357e9b630b309418280697eb2b67a81ba7f047a2be1fbd1e3374502593d4275f6e1271d23b842f697c147b11a51d2333b1285f384135c122007e72110c4dab4f52b81e1e04b7891b4d3809bb733d883007a81b2d6ea7661d4baa1c2806afee2b649c199b9f460b498e420a3f959e1aa3e5ad48a1459017160399e08ddd154186168b5819372405120289134bad45a1215c0f3e41358f392333112900bda43a2e261e9f9a19460b99e0498e8616420a8b583f3224050801891345a1215c9d640d31bc1f2a06bff02966a61ba9b50b21540d042553b1275f6e1271d241352333c12200a47d7250259f9a19460b9dc4498e600f420a5dbc3f9268116dd0901799e08ddd861689138b58240545a1215cbc1fbfae4c266bcc70126fd15f3841358f392333c12200a47b72110a438e3f3d480b479c821581d774139be177db45a1793a12020f3e85552405215c41352333112900bd891326022a563c53b4a61ba93b296095d570126fd100a47b724c26524e0c1e044b3b1d4e1b4a92183a09260697eb3d882b67398300a9947b4c283b0c4bad4fa6bc1f5a0ebff059b7c12200a7564c3c12713c6fd12d687a147d25051d9d640d312a062940733f4dae47a2be1fbdef57b651b32765c12200a57e1d0f61c15db97813621077d865c982158555240575da215686168bdf90e3a14516031949ae1caded89e19a19999e819b440baba76791498e4a0c420a4fa63f32152c5a0e080159270b215f382333b21d4135009c564c460c051d0c4b504fa61a045a0e1f4f59273c0904253b847c147bd16e1271601d4b398651b357b64daebe1fbdef733fc12200a57e294008337a37765c0f540d61c453249c190400999e0320440b0801498e0d34420a3f3d357e9b630b309418280697d62b61072b276551b393e947a2be1fbdef5f384135c12200a5733f1689db8b587613240575d72153801583c9641079c167bb600f87e05dc298199da0859d480b638f458c23335f38009a463f3d0833803578aa1c580eafa95ba64e0c4b3cad6f2e07377f316d1f4c96182a0695d529602765398657b693e94daebe1fbdefc12200a5712c3c093b4e3d8b1c04baaf1b5000944b38362c1e3ce7b21d008f39c6b21d005f3899b21d0041355ab21d0023333cb21d0011291db128b52900b21d0a3f8c4190440b64f4499d99c284155c0f83d85fc0761379dc8a16894216031929875681537538153520050e0247a2235d113fbe1fbd3361c7439a255b133dc12200b5291895d5976d701230076fd12d687a147d257f362f6f0521ac1c0a01abec093293e951b3398698193ef2a41b9be18fdea9679d641f4c88162a44af49a3468b430d2e73404daea7f087562005235dbe1fbd33255bc12200b519290003290725,
  0x11897019300950200007d3200009300d5700200950208370035030032001273156f020070027858030035035f2602006f020e57055b030058030629072b02002602eba801009701b8a801005b0367a801002b021ba701a50200a801041d4e1f4c3a092a06398627651b033d11290700a50282ae000037001cab00ad0200ae00ed9a0200ad02639a02002907199d0f999e819b440b6791498e420a3f3d47024135009a02a74a0000ab00a44a00005705504a00001b030c4d034f00004a0008377f35759618520d93e951b3a41ba9073380aa1cad6f956c2e36394d1a041d05bbacafa91f525514a7017e004d03004f00126fd471609218280697eb2b67274a956c2e36394d1a041d05bbac1f5273154d037e0000a94f071271d56f5f9418260697eb2b67a81ba586936b38092c593b4e294b7315a7013d117e0000ba1d05f0be0100a701aebe01004d03a2be010047021fc122bd0100be0118956c97eb93d42e07a81b6e122d6ea7667160aa1c2806afee2b649c199b9f272f460b0801498e0d34420a3f959e1aa3e5ad48a1450b2d9017160399e08ddd154186168b581937240512028913a5ef45a1215c0f3e3110731541358f392333112900bd01d37e00007315b27e00005514857e00003d116a7e000031101e3b842f697c147bb0500d55b5a81ba766532428060400272f032008010d34420a3f959e1aa3e5a1450b2d901716038ddd154186168b581937240512028913215c0f3ebc1fbf102b61072b7211a51d41358f3923331129c122007e00bb60f4661065c982158153200525588a1687dd8c1791e5a21aa14516031547aa1cafa94e0c4ba4560e592704000323500d53b17c147b26192199621b4a2606859daded89e12963480b9a3d9f95638f458c3e0a43255bb855b5a81ba7f04dae47a2a51d072b2b61721123338f39413500bf7e10a74a0caa1c4f52af701e0430071d4e2f6c3a09943b39832d683d8800aca97b4c281a268338097a143b4e7db11c04520d1f5251234e0c02004ba70521aa1c0a01af490d2e072b4dae3d8855b5a81ba7f0a51d0932aded1b4a260629639a3d3e0a432547a22b617211413500bf7e1921a74a0caa1c4f52af701e0430071d4e2f6c3a09943b39832d687a147db1520d5123020005210a011b4a092f2606aded29639a199d0f999e819b440b6791498e0d34072b2b61721147a24dae3d8855b5a81ba7f0a51d00bf7e432516875689f720052555841583c9641063b95c0f8be261c423335f38009d80660f0525552156841586f383c99c19641081]

theorem accepted : checkW (cnfC 3 32 E0) fk 8 words = true := by
  decide +kernel

end PEqualNP.Outside.L_lib_27389

open PEqualNP.Outside.L_lib_27389 PEqualNP.Outside.L_lib_27389.Chk in
theorem PEqualNP.Outside.L_lib_27389 :
    ∀ (E : List (ℕ × ℕ)),
  E = [(0, 1), (0, 13), (0, 14), (0, 18), (1, 3), (1, 6), (1, 10), (2, 3), (2, 19), (2, 29), (2, 31), (3, 22), (3, 26), (3, 28), (4, 6), (4, 9), (4, 12), (5, 21), (5, 22), (5, 29), (5, 31), (6, 18), (6, 25), (6, 27), (7, 20), (7, 24), (7, 28), (7, 30), (8, 13), (8, 14), (8, 15), (8, 24), (8, 28), (9, 20), (9, 27), (9, 30), (10, 11), (10, 16), (10, 17), (10, 26), (10, 29), (11, 21), (11, 25), (11, 31), (12, 14), (12, 28), (12, 30), (12, 31), (13, 20), (13, 27), (14, 27), (15, 16), (15, 17), (15, 19), (15, 25), (15, 29), (16, 21), (17, 18), (17, 23), (18, 20), (18, 24), (19, 21), (19, 22), (22, 23), (22, 25), (23, 26), (23, 29), (24, 27), (25, 28), (27, 31)] →
  ¬ ∃ col : ℕ → Fin 3, ∀ e ∈ E, col e.1 ≠ col e.2 := by
  intro E hE
  subst hE
  rintro ⟨col, hcol⟩
  exact checkW_sound _ fk 8 words accepted (col_sat 3 32 (by decide) E0 col hcol)
