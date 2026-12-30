# Seltene Erfolge und die Folgen der Entscheidungen

Für Jonathan Radeck durch OpenAI Codex am 30.12.2026. **Hilfsbeweis.** Der Ausgangspunkt sind die binären Intervalle von [Hilfssätze](Hilfssaetze.md), die Viertelzerlegung [Linear](Linear.md) und die Rechnung für seltene Misserfolge [HochWege](HochWege.md). Der Ausschluss eines Wechsels auf den kleineren Arm bei einem Misserfolg benutzt [CONTACT](../CONTACT.md). Mit der gewöhnlichen Austauschrekursion von Donald A. Berry bleiben die einzelnen Beobachtungen die Schritte des Gitters. Geometrische Wartezeiten werden hier bei Rückkehr zum bisherigen Minimum benutzt. Ein Vorschreiben von Misserfolgsserien wie bei den Erfolgsserien von Liuning Peng wäre für die optimale Politik nicht begründet.

## 1. Rahmen

Sei $0<p\le\kappa$ klein, $P=\sqrt{1-p}$, $A=pL$ groß, $M=pN$ und $M+1\le u A$ mit kleinem $u$. Konstanten bleiben gleichmäßig für kleinere $\kappa,u$ nach der einmaligen Wahl der übrigen festen Größen. Zwei unabhängige Beta-Stapel mit Massen $S_0,T_0\in[L/2,2L]$ haben Anfangsmittel $p_1,p_2\in[p/2,2p]$. Mit den Erfolgszahlen $K_i,J_j$ und den Posteriormitteln $p_{1,i},p_{2,j}$ seien

$$
 \begin{aligned}
  X_i&=(K_i-p_1 i)/P,\qquad
  U_i=L(p_{1,i}-p)/P=U_0+L X_i/(S_0+i),\\
  Y_j&=(J_j-p_2 j)/P,\qquad
  V_j=L(p_{2,j}-p)/P=V_0+L Y_j/(T_0+j).
 \end{aligned}
$$

Wir setzen $|U_0|\le C$, $a=pi$, $b=pj$, $k=a+b$, $H=1+M-k$. Ein Punkt ist zulässig bei $i+j\le N$ und $K_i+J_j\le\eta A$ für eine genügend kleine feste Zahl $\eta>0$. Wie in HochWege gelten die verschiedenen Schranken bis zu einem zusätzlichen Schritt.

Verglichen wird die Lage $Z_{ij}=U_i-V_j+c(i,j,U_i)$, mit $|Z_{00}|\le C$. Für $H\ge1$ und die fraglichen Höhen einschließlich der Zwischenwerte gelte die folgende Schranke. Wir setzen sie zur Vereinfachung auf dem ganzen Rechteck $p/3\le p_{1,i},p_{2,j}\le 3p$ in den Mittelvariablen voraus, auch bei festgehaltenen Höhen und veränderten Zeiten. Für die spätere Anwendung ist die Funktion dort durch dieselbe Formel definiert.

$$
 \begin{aligned}
 |c|&\le C u\sqrt H,&
 |c_i|+|c_j|&\le C u p/\sqrt H,&
 |c_{ij}|&\le C u p^2/H^{3/2},\\
 |c_U|&\le C u\sqrt H/A,&
 |c_{Uj}|&\le C u p/(A\sqrt H).
 \end{aligned}                                                       \tag{1}
$$

Die Indizes an $c$ sind hier partielle Ableitungen bei festgehaltenen übrigen Variablen. Wenn später die Rollen getauscht werden, darf die Höhenabhängigkeit auch am zweiten statt am ersten Stapel liegen, mit den entsprechend vertauschten Ableitungsbedingungen. Wir behandeln beide Möglichkeiten.

Die binären Entscheidungen $\pi_{ij}=1$ für den ersten bzw. $0$ für den zweiten Stapel erfüllen bei den betrachteten Punkten

$$
         \pi=1\ \Longrightarrow\ Z\ge-C_1\rho,\qquad
         \pi=0\ \Longrightarrow\ Z\le C_1\rho .                      \tag{2}
$$

Es gelte zusätzlich die folgende Regel. Ist in einem Zustand der zweite Arm ausgewählt und hat der erste dort höchstens seine Masse, so kann nach einem Misserfolg allein auf dem ersten Arm die Entscheidung nicht zum ersten Arm wechseln. Ebenso bei vertauschten Rollen. Die Regel bezieht sich auf die beiden aufeinanderfolgenden Entscheidungen an diesen Gitterpunkten. Ein auf dem betrachteten Weg erfolgender Wechsel bei einem Misserfolg muss also zum Arm mit zuvor strikt größerer Masse führen.

Die Anfangsschicht sei $i+j=R$ mit $pR\le1$. Auf dieser Schicht darf ein beliebiges Intervall aktiv sein. Die weiteren aktiven Punkte werden durch die Regel

$$
             w_{ij}=\pi_{ij}w_{i-1,j}+(1-\pi_{ij})w_{i,j-1}          \tag{3}
$$

mit binären Gewichten und null bei fehlenden Vorgängern bestimmt. Wir lassen beliebige Entscheidungen in einer Anfangszeit bis zu einer Schicht $i+j=R_1\ge R$ mit $pR_1\le2$ zu, einschließlich dieser Schicht. Danach gelten (2) und die Wechselregel, sobald beide beteiligten Punkte die Anfangszeit verlassen haben. Das ist der einzige Unterschied zu einem Start am Ursprung mit den beiden Regeln von Anfang an. Die Aussagen über mögliche Wege sind unabhängig von der Wahl der Entscheidungen im zulässigen Bereich. Bei Fragen zu einem bestimmten Endpunkt brauchen wir immer nur sein Vorgängerrechteck.

## 2. Ziele der Rechnung

Für einen festen Endpunkt und jedes Intervall $I$ gilt bei kleinem festem $\rho$ mit von weiterer Verkleinerung unabhängigen Konstanten

$$
 \begin{split}
 \mathbb E\bigg[\mathbf1_{\{\text{zulässig und möglicherweise aktiv}\}}
       \left(1+\frac{|U_i|}{\sqrt{1+k}}\right)
                \mathbf1_{\{Z_{ij}\in I\}}\bigg]
 \le \frac C{\sqrt{(1+a)(1+b)}}
          \min\left(1,\frac{1+|I|}{\sqrt{1+k}}\right).
 \end{split}                                                         \tag{4}
$$

Möglich bedeutet hier unter irgendeiner mit den Voraussetzungen vereinbaren Wahl. An einer Schicht nach dem Start sind die beiden Kandidaten die möglichen äußersten Folgezellen, also diejenigen mit $|w_{i-1,j}-w_{i,j-1}|=1$. Für feste $D_0\ge1$ sei $P_l$ die Wahrscheinlichkeit, dass auf der Schicht $i+j=l$ ein zulässiger solcher Kandidat mit $|Z_{ij}|\le D_0$ möglich ist. Für $K\ge10$ gilt

$$
             p\sum_{pl\ge K}P_l
               \le C\big((K+1)^{-1/4}\log^2(K+2)+\sqrt u\big).       \tag{5}
$$

Die Normierung mit $p$ ist notwendig, weil ein Zeitintervall fester effektiver Länge von der Größenordnung $1/p$ Beobachtungen enthält. Wir werden die möglichen Endpunkte deshalb bei der Randrechnung in Gruppen von dieser Größe zusammenfassen. Die Konstanten in (4), (5) bleiben bei der späteren Wahl kleinerer $\eta,u,\kappa,\rho$ gültig.

## 3. Gemeinsame Tiefstände

### 3.1 Zwei Höhen längs eines gewählten Wegs

Jeder aktive Punkt lässt sich über tatsächlich ausgewählte Vorgänger zurückverfolgen. Betrachte einen solchen Weg nach der Anfangszeit, wobei wir seinen ersten Punkt unmittelbar nach der Ausnahmeschicht als neuen Start zulassen. Wir führen längs des Wegs zwei Höhen $\widehat U,\widehat V$ mit Differenz genau $Z$. Bei einer Änderung des ersten Stapels erhöhen wir $\widehat U$ um $\Delta U+\Delta c$, bei einer Änderung des zweiten $\widehat V$ um $\Delta V-\Delta c$. Im jeweils anderen Fall bleibt die Höhe unverändert. Wir können ab dem Ursprung mit $\widehat U_0=0$, $\widehat V_0=-Z_{00}$ beginnen und bis zum neuen Start einen beliebigen Weg wählen. Bis zu diesem Start ist der Betrag beider Höhen durch $C(1+B_0)$ beschränkt, wobei $B_0$ die Zahl der Erfolge beider Stapel in den ersten $\lceil 4/p\rceil$ Beobachtungen bezeichnet, jeweils bis zur betrachteten Endlänge abgeschnitten. Dies folgt aus (1), den Anfangsschranken und den Schrittgrößen.

Zerlege die nachfolgenden Züge in Blöcke auf demselben Arm. Wenn ein Block am ersten Arm beginnt, ist die Differenz am Beginn nach dem vorigen zweiten Block höchstens $C_1\rho$. Nach jedem seiner Schritte ist sie mindestens $-C_1\rho$. Die erste Höhe kann im ganzen Block daher um höchstens $2C_1\rho$ unter ihren Anfangswert sinken. Entsprechend gilt das auf dem zweiten Arm. Im allerersten Block ist anstelle dieser Schranke $C(1+B_0)$ erlaubt.

Sei $D$ die größte negative Tiefe unter null der beiden Höhen längs eines beliebigen Präfixes. Jede weitere Abnahme des gemeinsamen Minimums wird blockweise gezählt. Ein Block, in dem ein neuer Tiefstand eintritt, kann bis auf die ersten zwei Blöcke wie folgt einem Erfolg zugeordnet werden.

* Erfolgt vor dem ersten neuen Tiefstand im Block ein Erfolg desselben Arms, so enthält der Abschnitt vom Blockanfang bis zu diesem Tiefstand einen Erfolg und endet beim eigenen bisherigen Minimum.
* Andernfalls begann der Block mit einem Misserfolg. Der Wechsel ging also zum Arm mit zuvor größerer Masse. Der vorige Block muss mit einem Erfolg begonnen haben. Denn wenn auch er nach Misserfolg zu einem Arm mit größerer Masse gewechselt hätte, wäre dessen Masse bis zum jetzigen Wechsel nur noch gewachsen. Am jetzigen Wechsel ist die Höhe des vorigen Arms höchstens $C\rho$ über der Höhe des soeben begonnenen Arms vor dessen erstem Schritt, denn dessen Misserfolg senkt seine Höhe. Auch ohne diesen letzten Zusatz folgt die Schranke mit $C\rho+Cp$ aus dem ersten Schritt. Da die Höhe des neu gezogenen Arms innerhalb des soeben begonnenen Blocks bis zum neuen Tiefstand nur um $2C_1\rho$ sinken konnte, endet der vorige Block höchstens $C(\rho+p)$ über seinem eigenen bisherigen Minimum.

Wir erhalten auf beiden Stapeln Abschnitte mit mindestens einem Erfolg, die innerhalb von $C(\rho+p)$ des jeweiligen bisherigen Minimums enden. Jeder Block wird höchstens zweimal benutzt. Durch Behalten nur eines Abschnitts je Block erhalten wir Abschnitte mit disjunkten Schritten auf jedem Stapel. Bezeichne ihre Anzahlen bis zum betrachteten Punkt mit $n_1,n_2$. Dann gilt

$$
                   D\le C(1+B_0)+C\rho(n_1+n_2).                   \tag{6}
$$

Die Aussage gilt für jedes Wegpräfix, ohne dass dieser Weg vor Kenntnis der Ergebnisse ausgewählt sein müsste.

### 3.2 Einarmige Rekordzeiten

Für den Vorwärtsvergleich am ersten Stapel sei $d\le i$ eine zunächst beliebige Präfixlänge mit $X_d<0$. Bis zum Erreichen dieser Länge ist $K_d\le p_1d$, also sind alle $|U_l-U_0|$ bis $d$ höchstens $Cpd$. Setze

$$
       \mathcal H_j=1+M-pj,\quad
       D_i(d)=u p\sum_{\nu=1}^d(H+a-p\nu)^{-1/2}.
$$

Wegen $H+a=1+M-b$ ist $D_i(d)$ bis auf feste Faktoren $u p d/\sqrt{H+a}$. Längs des betrachteten Wegpräfixes durchläuft der andere Zähler höchstens die Zeit $j$. Nach (1) sind sämtliche Änderungen von $c$ bei Zügen des ersten Arms einzeln durch

$$
          C u\left(\frac p{\sqrt{H+a-p l}}
                  +\frac{\sqrt{1+M}}A(p+\xi_l)\right)               \tag{7}
$$

beim Schritt $l$ beschränkt, mit Erfolgsindikator $\xi_l$. Der zweite Summand entfällt bei Höhenabhängigkeit nur am anderen Arm. Die Summe bis $d$ ist höchstens $C D_i(d)$ wegen $K_d\le Cpd$ und $(1+M)/A\le u$. Ziehe vom zentrierten Höhenweg $U_l-U_0$ die laufende Summe von (7) ab und nenne das Ergebnis $W_l$. Dies ist eine Folge auf dem eigenen Stapel. $W_l-\widehat U_l$ ist nicht zunehmend, mit Gesamtänderung höchstens $C D_i(d)$ bis $d$.

Auf dem anderen Stapel verwenden wir als Ausgangsfolge

$$
                 V_v-U_0-c(0,v,U_0)
$$

bzw. $V_v-U_0-c(0,v,V_v)$ bei Höhenabhängigkeit am zweiten Arm. Für einen Schritt $v$ dieses Stapels bei festem erstem Zähler $l\le d$ brauchen wir eine obere Schranke für

$$
          |\Delta_v c(l,v)-\Delta_v c(0,v)|
$$

mit den jeweils richtigen Höhen. Bei erster Höhenabhängigkeit genügt durch Integration in (1), mit $\mathcal H_v=1+M-pv$,

$$
   C u p\left(
       (\mathcal H_v-pd)^{-1/2}-\mathcal H_v^{-1/2}
                          +\frac{pd}{A\sqrt{\mathcal H_v-pd}}\right). \tag{8}
$$

Denn der Abstand zwischen der ersten Höhe und $U_0$ ist durch $Cpd$ beschränkt. Bei zweiter Höhenabhängigkeit tritt anstelle des letzten Anteils einschließlich des Vorfaktors der Betrag

$$
       C u\frac{\sqrt{\mathcal H_v}-\sqrt{\mathcal H_v-pd}}A
                          (p+\xi'_v)                                  \tag{9}
$$

mit dem Erfolgsindikator des zweiten Stapels auf. Für (9) integriert man die gemischte Ableitung in der ersten Zeit und der zweiten Höhe. Beim zeitlichen Anteil in (8) ist ebenfalls erst über die erste Zeit zu integrieren.

Die Summe dieser zusätzlichen Schranken bis $j$ ist höchstens $C D_i(d)$. Für die Differenz der inversen Wurzeln vergleiche mit dem Integral in $pv$. Die Summe ist bis auf einen festen Faktor durch $C u(\sqrt{H+a}-\sqrt{H+a-pd})$ beschränkt. Das gilt auch beim Ersetzen der Integrale durch die Summen, weil die Differenzen der inversen Wurzeln auf einem Schritt höchstens um feste Faktoren variieren. Der weitere Summand aus (8) kostet höchstens $C u pd\sqrt{1+M}/A$. Für (9) genügt das Maximum der Wurzeldifferenz und die Schranke $pj+J_j\le C(u+\eta)A$.

Ziehe diese laufenden oberen Schranken von der Ausgangsfolge auf dem zweiten Stapel ab und nenne das Ergebnis $W'_v(d)$. Dann ist $W'_v(d)-\widehat V_v$ nicht zunehmend und sein Betrag höchstens $C D_i(d)$, solange der erste Arm höchstens bis $d$ gelangt und $K_d\le p_1d$ gilt. Die Schranken bleiben gültig mit einem größeren Parameter $d'\le i$ in (8), (9), mit Gesamtkosten $C D_i(d')$.

Alle einarmigen Folgen $W,W'$ haben bis zum Verlassen der eigenen Schranke $\eta A$ auf die Erfolgszahlen die folgende Eigenschaft. Ein Erfolg erhöht die Höhe um mindestens eine feste Zahl, ein Misserfolg senkt sie um einen Betrag zwischen $cp$ und $Cp$. In der Tat liegen die prädiktiven Mittel zwischen $cp$ und $Cp$, denn $S_0,T_0$ sind mit $L$ vergleichbar und die Erfolgszahlen durch $\eta A$ beschränkt. Die Zusätze in (7) bis (9) und die Änderungen der abgezogenen Ausgangsverschiebung sind an Erfolgen höchstens $Cu$ und an Misserfolgen höchstens $Cup$. Für die nächste Rechnung dürfen wir jeden Stapel beim ersten Überschreiten seiner eigenen Schranke stoppen.

Für die umgekehrte Vorwärtsrechnung, also eine Präfixlänge am zweiten Stapel mit $Y_d<0$, werden die Rollen und das Vorzeichen von $Z$ getauscht. Die erneute Zentrierung beim Ausgangswert des nun ersten Stapels verhindert dabei jede Abhängigkeit der Schranken von $|V_0|$. Die beiden behandelten Arten der Höhenabhängigkeit stellen sicher, dass dieselbe Rechnung gilt.

### 3.3 Anzahl der Rückkehrzeiten

Für jede der einarmigen Folgen aus §3.2 zählen wir mit kleinem festem $d_0>0$ folgende Zeiten. Beginne bei null. Warte auf den nächsten Erfolg und dann bis zum ersten Zeitpunkt, zu dem die Höhe höchstens $d_0$ über dem laufenden eigenen Minimum liegt. Von diesem Zeitpunkt an wiederhole die Regel. Alle Zeiten sind Stoppzeiten des einzelnen Stapels. Für kleine feste $\rho,\kappa$ gilt $C(\rho+p)\le d_0$. Weil die Differenz zum längs des Wegs gebildeten Wert nicht zunimmt, endet jeder zugeordnete Abschnitt aus §3.1 auch in der einarmigen Folge höchstens $d_0$ über deren laufendem Minimum. Die Anzahl $n_1,n_2$ solcher disjunkten Abschnitte ist daher höchstens die Zahl der erreichten Rückkehrzeiten bis zum betrachteten Punkt, durch sukzessive Wahl der frühestmöglichen Rückkehr.

An jeder Rückkehrzeit einschließlich null eröffnet sich ein neuer Versuch. Fehlt während der nächsten $r_0=\lfloor c_0/p\rfloor$ Beobachtungen ein Erfolg, so sinkt bis zur nächsten erreichten Rückkehr das laufende Minimum um mindestens $d_0$. Dazu wählt man zuerst $c_0$ genügend klein, dann $d_0$ genügend klein im Verhältnis zu $c_0$, dann $\kappa$ genügend klein. Für einen Stapel mit $n$ erreichten Rückkehrzeiten und Tiefe $D'$ des eigenen Minimums unter dem Anfangswert sind daher höchstens $D'/d_0$ dieser $n$ Versuche lang, das heißt ohne Erfolg in den ersten $r_0$ Beobachtungen.

Wir präzisieren die dabei zugelassene Ausnahme. Die Größe $B(W)$ einer festen Folge sei die größte Zahl $n\ge1$ von erreichten Rückkehrzeiten ab Anfang, für die mindestens die Hälfte der zugehörigen Versuche kurz war, oder null. Dann gilt gleichzeitig an jeder erreichten Stelle

$$
                   n\le 2D'/d_0+B(W).                              \tag{10}
$$

Zum Vergleich mit $W'_v(d)$ reicht eine abzählbare Familie. Für die ganze Zahl $m\ge1$ verwende $d_m=\max\{d\le i:D_i(d)\le m\}$. Zu jeder betrachteten Länge $d$ passt $m=\max(1,\lceil D_i(d)\rceil)$ und $d_m\ge d$. Definiere $B$ als Maximum von $B_0$, von $B(W)$ und von $(B(W'(d_m))-m)_+$ für alle $m$, mit beiden möglichen Rollen der Stapel. Diese Definition bezieht sich bei der Randschätzung auf feste obere Endzähler einer Gruppe, wie unten ausgeführt.

Aus (6), (7) bis (10) folgt für den betrachteten Weg bis zur ersten Länge $d$ oder jedem anderen Erreichen ebendieser Länge

$$
 D\le C(1+B)+C\rho\big(D+1+B+D_i(d)\big).
$$

Die Tiefen der einarmigen Folgen unter ihren eigenen Anfangswerten sind nämlich durch $C+D+C D_i(d)$ beschränkt. Absorption, (7) und die Formel für $U_d$ ergeben für alle Präfixe

$$
           X_d\ge-C(1+B)-C D_i(d) \qquad(0\le d\le i),               \tag{11}
$$

und entsprechend für $Y$. Nichtnegative Höhen erfüllen (11) ohnehin. Der Teil bis zur Ausnahmeschicht ist bereits durch die Schranken am Anfang erfasst. Eine Variante für einen Randkandidaten benutzt den aktiven Vorgänger und erlaubt einen weiteren beschränkten Schritt.

Für einen Start ohne Ausnahme am Ursprung mit $|Z_{00}|\le C_1\rho$ können in (6) die Kosten $C(1+B_0)$ geringer sein. Eine solche Verschärfung für die unverschobenen Höhen wird gesondert behandelt.

## 4. Feste Endzeiten und Gruppen im Randvergleich

Für (4) verwenden wir die festen Endzeiten $i,j$ selbst als obere Endzeiten. Für (5) teilen wir bei festem $l=i+j$ nach dem ganzzahligen Teil von $pi$ ein. In jeder Gruppe seien $i_*,j_*$ die jeweiligen Maxima beider Zeiten, einzeln höchstens $N$. Die Summen der skalierten Längen wachsen durch dieses Ersetzen um höchstens eins. Verwende $a_*=pi_*, b_*=pj_*$ und $H_*=\max(1,1+M-a_*-b_*)$. Für die gemeinsamen Abschätzungen in §3 wird in den deterministischen Zusätzen mit $i_*,j_*,H_*$ gearbeitet. Die so entstehenden Nenner unterscheiden sich an benutzten Stellen von den ursprünglichen um höchstens eine feste Zahl, also höchstens um einen festen Faktor. Insbesondere benutze in (8), (9) $\mathcal H_v=H_*+a_*+b_*-pv$. Die jeweiligen oberen Schranken gelten nach Erhöhung der Konstanten weiterhin. Bei $c(0,v)$ ist die Zeit $v$ stets höchstens $N$.

Die Zahl $B$ aus §3 werde noch durch das Maximum mit den Erfolgszahlen in den letzten $\lceil 2/p\rceil$ Schritten jeder oberen Länge vergrößert. Die ausgelassenen Anfangs- und Endstücke haben somit insgesamt höchstens $C(1+B)$ absolute Höhenänderung, auch bei den zusätzlich geneigten Folgen. Im Gruppengebrauch lassen wir eine weitere Ausnahme zu, wenn die Gesamterfolgszahl bis zu den oberen Zeiten $2\eta A$ überschreitet. Wie in HochWege §4.1 ist bereits die Wahrscheinlichkeit einer solchen Überschreitung auf den beiden vollständigen Stapeln höchstens $C_\eta e^{-c_\eta A}$. Man kann diese Ausnahme vor jeder Einteilung nur einmal für alle Gruppen und Schichten herausnehmen. Der Zusatz zu (5) ist höchstens $C_\eta(1+M)e^{-c_\eta A}$, bei kleinem $u$ auch höchstens $\sqrt u$. Verwende in §3 bei Bedarf $2\eta A$ für die einzelnen Stopps.

### 4.1 Zusätzliche Bedingung am linken Rand

Für die im Folgenden festgehaltenen oberen Zeiten seien $r,r'$ die kleinsten ganzen Zahlen mindestens eins mit

$$
 \max_{d\le i_*}|X_d|\le r\sqrt{1+a_*},\qquad
 \max_{d\le j_*}|Y_d|\le r'\sqrt{1+b_*}.
$$

Am linken Kandidaten ist außer (11) in beiden Richtungen ein Rückwärtstest am ersten Stapel nötig, wenn $|Z_{ij}|\le D_0$. Betrachte

$$
 W_d^-=X_{i_*-d}-X_{i_*}
       +C_2\left(
            \frac{r\sqrt{1+a_*}}L d+
              u p\sum_{\nu=1}^d(H_*+p(\nu-1))^{-1/2}\right).        \tag{12}
$$

Die angefügten Inkremente sind höchstens $p/8$ für genügend kleine $u,\eta$, denn $r\sqrt{1+a_*}\le C((u+\eta)A+1)$ im betrachteten Bereich. Wir lesen bis $d_*=\max(0,i_*-\lceil4/p\rceil)$. Nach dem ersten Unterschreiten von $-C_3(1+B)$ ist jede weitere Abnahme des laufenden Minimums höchstens $C_4\rho$. Die Konstanten $C_2,C_3,C_4$ sind vorher fest und genügend groß gewählt.

Zum Beweis folgt man wie in Hilfssätze §2 den jeweils kleinsten aktiven ersten Zählern. Wenn diese Zahl von $d$ bis $e$ steigt und der zweite Zähler dabei gleich $v$ bleibt, wurde bei jedem Zähler $d\le z<e$ der mögliche nächste zweite Schritt an $(z,v+1)$ verworfen. Am Ende des Blocks wird er angenommen oder $(e,v+1)=(i,j)$ ist der Kandidat selbst. Für den Rückwärtsvergleich der Verschiebung in dieser Zeile genügt nach (1) die Schranke

$$
 |c(z,v+1)-c(e,v+1)|
   \le C u p\sum_{\nu=z+1}^e(H+p(i-\nu))^{-1/2}
                  + C u\frac{\sqrt{1+M}}A|X_e-X_z|.                \tag{13}
$$

Dabei wurden $K_e-K_z=p_1(e-z)+P(X_e-X_z)$ und $(1+M)/A\le u$ eingesetzt. Bei Höhenabhängigkeit nur am zweiten Arm entfällt der letzte Summand. Die Tests ergeben $U_z-U_e\ge-2C_1\rho-|c(z,v+1)-c(e,v+1)|$, mit einer festen Ausnahme beim ersten rückwärts gelesenen Block. Wie in HochWege (7) absorbiert man den letzten Term von (13) und berücksichtigt den Wechsel der Massen mit $Cr\sqrt{1+a_*}(e-z)/L$. Dies ergibt die nötige Abnahmeschranke für die Rückwärtsfolge. Der Wechsel zur oberen Endzeit kostet vor dem wirklichen Blockanfang höchstens $C(1+B)$ und in den Nennern nur feste Faktoren. Das fehlende Stück am Ursprung und die Ausnahmeschichten werden durch den Stopp bei $d_*$ ganz ausgelassen. Alle Tests im benutzten Bereich unterliegen (2), und für die Rückwärtsrichtung ist keine Wechselregel nötig.

Sei $m$ die Zahl der weiteren Abnahmen nach dem ersten strikten Unterschreiten dieser Grenze, beides nur bis $d_*$ gezählt. Bei Ausbleiben eines solchen Unterschreitens sei $m=0$. Das danach rückwärts gelesene Anfangsstück des Stapels hat höchstens $\lceil4/p\rceil$ Schritte und kostet insgesamt höchstens $C(1+B)$. Dann gilt bis zur oberen Gesamtlänge, mit den beschränkt vielen effektiven Zeiteinheiten am Schluss der Rückwärtslesung berücksichtigt,

$$
                        \min W^-\ge-C(1+B+m).                       \tag{14}
$$

Die Höhe des ersten Unterschreitens ist durch den einzelnen beschränkten Schritt kontrolliert. Für jeden der ersten $m$ Versuche ab dem ersten Unterschreiten und ab jeder der vorletzten weiteren Abnahmen dürfen in den nächsten $r_0$ Schritten keine Erfolge auftreten. In der Tat senkt im Rückwärtsweg ein Erfolg um eine feste Zahl ab, während die bis dahin angesammelten positiven Inkremente höchstens $C c_0$ betragen. Dies wäre bei der Wahl der kleinen Konstanten eine zu große Abnahme. Für diese $m$ Versuche stehen jeweils mindestens $r_0$ Schritte zur Verfügung, weil eine weitere Abnahme tatsächlich erreicht wird. Die Abschnitte sind also disjunkt.

### 4.2 Folgen an den Endpunkten

Setze im Randvergleich

$$
      I_a=\log(2+a_*)+u a_*/\sqrt{H_*+a_*},\qquad
      J_k=\log(2+k)+u k/\sqrt{1+M}.
$$

Wir werden die Rechnung bei $k\ge10$ verwenden. Für die spätere Wahrscheinlichkeitsrechnung ist es nützlich, $b_0=1+B+m$ zunächst als feste Größe zu behandeln. Aus (11), (12), (14) folgt

$$
     |X_{i_*}|\le C b_0+C(1+r)u a_*/\sqrt{H_*+a_*}
                              \le C(1+r)b_0 I_a.                    \tag{15}
$$

Dies benutzt $(1+M)/A\le u$ für den linearen Anteil der Neigung. Wegen (1), $|Z_{00}|\le C$ und $|Z_{ij}|\le D_0$ ergibt sich außerdem

$$
      |Y_{j_*}|\le C(1+r)b_0 J_k,\qquad
      Y_{j_*-d}-Y_{j_*}\ge-C(1+r)b_0 J_k
                                  \quad(0\le d\le j_*).              \tag{16}
$$

Denn die gesamte Änderung der Verschiebung ist durch $Cu k/\sqrt{1+M}+Cu\sqrt{1+M}(|X_i|+|Y_j|)/A$ beschränkt, durch dieselbe Rechnung wie in (13) mit beiden Stapeln. Die Höhenfehler werden absorbiert. Auch $u a_*/\sqrt{H_*+a_*}\le C u k/\sqrt{1+M}$ durch Monotonie. Die untere Schranke für $Y$ folgt aus (11). Die Änderung der Lage bis zu den oberen Zeiten kostet höchstens $C(1+B)$.

Für die Intervallbedingung am Kandidaten müssen wir keinen Punkt mit $i_*+j_*>N$ auswerten. Bei festen Worten des einen und allen bis auf ein mittleres Viertel des anderen Stapels kosten die möglichen Endhöhen des übrigen Stapels ein Intervall der Länge $C(1+B)$, sobald der betreffende Stapel genügend lang ist. Tatsächlich verändern das Austauschen von höchstens $\lceil 2/p\rceil$ Endschritten und die dadurch entstehenden Zeitänderungen die Höhen und die Verschiebung um höchstens $C(1+B)$. Für verschiedene erfolgreiche Zähler im mittleren Viertel hat die Lage bei festen Zeiten nach (1) eine von null getrennte Steigung in dem jeweiligen Endzähler. Man kann als feste Zeiten ein beliebiges Paar aus der Gruppe nehmen, den zulässigen Bereich dabei bei Bedarf bis $3\eta A$ erweitern. Diese Festlegung benutzen wir auch nach einem Vergleich zweier Worte, die sich in einer beschränkten Anzahl von Einträgen unterscheiden.

## 5. Wahrscheinlichkeiten einschließlich der Rückkehrzahlen

Wir geben den Maßwechsel genauer an, weil eine bloße getrennte Abschätzung der großen Rückkehrzahlen und der Überlebenswahrscheinlichkeiten einen Verlust in der Größenordnung eines Logarithmus verursachen kann.

### 5.1 Ausnahme mit Änderung weniger Einträge

Arbeite zunächst mit unabhängigen Bernoulli-Wörtern der jeweiligen Anfangsmittel $p_1,p_2$. Für die beiden Stapel zusammen reicht eine Auswahl unter den folgenden Möglichkeiten. Jede Möglichkeit mit Index $n\ge1$ hat für ihre verlangten Ergebnisse ein Verhältnis der ursprünglichen Wahrscheinlichkeit zur geänderten Wahrscheinlichkeit höchstens $C e^{-c n}$. Dabei können wir die geänderten Wörter mit zwei ursprünglichen unabhängigen Wörtern so koppeln, dass zusammen höchstens $C n$ Einträge geändert wurden.

1. Bei $n$ erreichten Rückkehrzeiten aus (10) mit wenigstens der Hälfte kurzer Versuche verdopple die Erfolgswahrscheinlichkeit für jeden der ersten $n$ Versuche bis zum ersten Erfolg oder bis zum Ablauf der $r_0$ Schritte. Die Wahl der Versuche ist in der jeweiligen Leserichtung vorhersehbar. Das neue Wort hat auf diesen Versuchen gegenüber dem ursprünglichen ein Wahrscheinlichkeitsverhältnis mindestens $2^{n/2}e^{-C p r_0 n}$. Es genügt die frühere Wahl von $c_0$ hinreichend klein. Bei gemeinsamer Verwendung derselben unabhängigen gleichverteilten Zahlen ist höchstens ein Eintrag pro Versuch verschieden, weil die Änderung mit dem ersten Erfolg im geänderten Wort endet.
2. Bei $n$ Erfolgen in den genannten Anfangs- oder Endstücken verdopple dort die Erfolgswahrscheinlichkeit bis zum $n$-ten Erfolg. Die Gesamtlänge der Stücke ist höchstens $C/p$, also ist das Verhältnis in der günstigen Richtung mindestens $2^n e^{-C}$. Wieder sind höchstens $n$ Einträge verschieden. Für $B_0$ als Summe kann man getrennt auf den größeren Beitrag abstellen.
3. Bei $n=m$ weiteren Abnahmen nach dem ersten Rückwärtsübertritt, nur bis $d_*$ gezählt, müssen die $n$ in §4.1 genannten Abschnitte von je $r_0$ Schritten erfolgsfrei sein. Die Parameter $r$ und $B$ in diesem Test werden vorher als feste ganze Zahlen gewählt. In rückwärtiger Leserichtung wird jeder verlangte Abschnitt ab seinem jeweils bestimmten Anfang zunächst unabhängig erzeugt. Enthält er genau einen Erfolg, so wird dieser in einen Misserfolg umgeändert. In allen anderen Fällen belasse man den Abschnitt. Auf dem geforderten Wort aus lauter Misserfolgen erhöht sich die Wahrscheinlichkeit um den Faktor $1+r_0 p_1/(1-p_1)\ge1+c$ je Abschnitt. Außerhalb dieser Abschnitte wird die ursprüngliche Verteilung benutzt. Falls bei der Erzeugung eines anderen Worts ein Versuch über den nächsten erforderlichen Stopp hinweggehen würde, beende man die Änderungen oder überspringe den überlappenden Versuch. Auf dem betrachteten Ereignis tritt dies nicht ein. Die Kopplung verändert höchstens $n$ Einträge.

Wähle für den Vergleich eine Möglichkeit, die den größten Beitrag zu $1+B+m$ bezeugt, oder das ursprüngliche Maß bei beschränkter Größe. Dann ist $1+B+m\le C(1+n)$. Es genügt bei der ersten Möglichkeit die Vereinigung über die zwei Rollen und die möglichen Folgen. Beim Abzug einer Zahl $m'$ in $B(W'(d_{m'}))-m'$ kann nur $m'\le n$ einen positiven Beitrag liefern. Bei der dritten Möglichkeit genügen $B\le C(1+n)$ und die möglichen Höhenklassen $r$. Die letzteren werden unten mitgezählt. Alle benötigten $n$ sind höchstens $C\eta A+C$, weil jede erreichte Rückkehr und jede weitere Abnahme einen Erfolg braucht. Für (4) entfällt die dritte Möglichkeit.

### 5.2 Einbindung der Beta-Wahrscheinlichkeiten

Bis zu den festen oberen Endzeiten ist der Quotient der Beta-Wahrscheinlichkeit zur unabhängigen Wortwahrscheinlichkeit nach HochWege (8) höchstens

$$
             \exp\big(C(X_{i_*}^2+Y_{j_*}^2)/A\big)                 \tag{17}
$$

auf dem betrachteten Gebiet. Für die Kopplung in §5.1 bezeichne mit $X^0,Y^0$ die ursprünglichen unabhängigen Wörter in zentrierten Einheiten, mit $r_1,r_2$ deren Höhenklassen wie am Anfang von §4.1. Die Differenzen aller Präfixsummen sind höchstens $Cn$. Daher können wir (17) nach dem Wechsel durch

$$
       \exp\big(C(r_1^2(1+a_*)+r_2^2(1+b_*))/A+C n^2/A\big)
$$

abschätzen. Der letzte Term im Exponenten wird von $e^{-cn}$ absorbiert, weil $\eta$ hinreichend klein ist. Die Klassen der geänderten Wörter sind höchstens $C(r_1+n)$ bzw. $C(r_2+n)$. Insbesondere ist die Zahl der nötigen vorab getroffenen Festlegungen aus §5.1 durch ein festes Polynom in $1+n+r_1+r_2$ beschränkt. Formal kann man zuerst über alle Festlegungen summieren und nach der Kopplung in jeder Klasse diejenigen fortlassen, deren Abstand die deterministische Änderungsgrenze überschreitet.

Nun liegen wieder unabhängige Wörter vor. Die notwendige Überlebensschranke (11) wird auf deren ersten Vierteln mit Grenze $-C(1+n)$ und derselben deterministischen Neigung benutzt. Für (12), (14) genügt auf dem letzten Viertel die feste Grenze $-C(1+n)$ mit der in (12) angegebenen Neigung. Wegen $r\le C(r_1+n)$ wird der lineare Teil der Neigung dabei mit diesem größeren Parameter verwendet. Auch die Schranken (15), (16) und die Intervallbedingungen übertragen sich mit dem Zusatz $C n$ bzw. mit einem festen Polynomfaktor in $1+n+r_1+r_2$. Insbesondere für (4) liegt die Vergleichslage des ursprünglichen Worts in einem um $Cn$ vergrößerten Intervall, falls die des geänderten in $I$ liegt. Der Vergleich benutzt die kleinen Ableitungen aus (1). Nach der Kopplung genügt der in (1) betrachtete Bereich mit einem festen Vielfachen von $\eta$.

Genau wie in HochWege §4.2 teile jedes ursprüngliche Wort in vier unabhängige Viertel, das letzte rückwärts gelesen und mit umgekehrtem Vorzeichen der zentrierten Schritte. Zur Schätzung der Höhenklasse darf für jede der höchstens acht Möglichkeiten ein Viertel bis zur ersten Überschreitung der dort angegebenen Schwelle exponentiell gekippt werden. Der gemeinsame Vorfaktor für den ersten Stapel ist

$$
             C\exp(-c\min(r_1^2,r_1\sqrt{1+a_*})),                  \tag{18}
$$

für den zweiten entsprechend. Dies schließt schon die Absorption des entsprechenden Exponenten von (17) ein, denn $r_1\sqrt{1+a_*}\le C((u+\eta)A+1)$ und $1+a_*\le Cu A$, ebenso für den zweiten Stapel. Ein mittleres Viertel bleibt auf jedem Stapel unverändert. Damit sind sämtliche festen Polynomfaktoren in $r_1,r_2,n$ mit den gemeinsamen Vorfaktoren aus (18) und §5.1 summierbar.

### 5.3 Anwendung der Überlebensschranke

Wir halten fest, welche Wahrscheinlichkeiten nach diesen Wechseln benötigt werden. Im ersten Viertel des ersten Stapels beträgt die deterministische Neigung aus (11) pro Schritt höchstens $C u p/\sqrt{1+a_*}$. Die Kippung kostet höchstens einen weiteren Drift $C p r_1/\sqrt{1+a_*}$. Der Vergleich durch Erhöhung der günstigen Schrittwahrscheinlichkeit und der Stoppbeweis aus HochWege (11), (12) ergeben für die dort benötigte Überlebensbedingung auf dem ersten Viertel die Schranke

$$
              C(1+n)(1+r_1)/\sqrt{1+a_*}.                          \tag{19}
$$

Die Schrittvarianzen sind in beiden Leserichtungen mindestens $cp$, die Höhenänderungen sind beschränkt. Die Vertauschung der seltenen Ereignisse vom negativen zum positiven Schritt ändert den Beweis für eine feste untere Grenze nicht. Für die letzte Viertelbedingung (12), (14) gilt mit $\gamma=1/16$ die Schranke

$$
       \frac{C(1+n)(1+r_1+n)}{\sqrt{1+a_*}}
                     (1+a_*/H_*)^\gamma .                           \tag{20}
$$

Falls $1+r_1+n\ge\sqrt{1+a_*}$ ist (20) ohnehin trivial. Im anderen Fall ist der vergrößerte lineare Anteil der Neigung weiterhin durch $Cup$ beschränkt. Genauer beträgt dieser Anteil höchstens $C p(1+r_1+n)/\sqrt{1+a_*}$ durch $(1+M)/A\le u$, der zeitabhängige Anteil ist genau der aus HochWege (12). Bei kleinen Längen, bei denen der Stopp $d_*$ in §4.1 das letzte Viertel abschneidet, ist $a_*$ beschränkt. Dann genügt eine größere Konstante. Auf dem letzten Viertel des zweiten Stapels kostet (16) analog höchstens ein festes Polynom in $1+n+r_1+r_2$ mal

$$
                       \min(1,J_k/\sqrt{1+b_*}),                     \tag{21}
$$

ohne den zeitabhängigen Anteil.

Eine Bedingung an die Endhöhe auf einem unveränderten mittleren Viertel von Breite $d$ kostet bei festgehaltenen übrigen Ergebnissen höchstens $C(1+d)/\sqrt{1+a_*}$, durch die maximale Binomialmasse und die feste Skalierung. Entsprechend auf dem zweiten Stapel. Für eine Bedingung an $Z$ benutzt man (1) und im Fall der Gruppen die Erläuterung am Ende von §4.2. Die Größen $n,r_1,r_2$ werden beim Aufstellen der vergrößerten Intervalle und der notwendigen Viertelbedingungen als Zahlen festgehalten. Für deren Wahrscheinlichkeit unter dem jeweils gekippten Maß darf man danach die definierenden Ereignisse dieser Zahlen weglassen, weil die gemeinsamen Vorfaktoren bereits abgezogen wurden.

## 6. Summen

Für (4) benutze die Vorwärtsbedingungen auf beiden Stapeln im ersten Viertel, geschätzt nach (19), und dazu die Bedingung an die Lage in einem unveränderten mittleren Viertel des längeren Stapels. Alle verwendeten notwendigen Bedingungen der gekoppelten ursprünglichen Wörter können wie in §5.3 nach der Festlegung der Zahlen geprüft werden. Der Zusatzfaktor $1+|U_i|/\sqrt{1+k}$ kostet höchstens ein festes Polynom in $1+n+r_1$. Summiere mit den gemeinsamen Vorfaktoren. Dies gibt genau (4).

Beim linken Kandidaten und $b_*\ge a_*$ fordern wir auf dem ersten Stapel beide äußeren Viertel nach (19), (20) und (15) in einem mittleren Viertel. Auf dem zweiten Stapel verlangen wir bei festem erstem die Bedingungen (19), (21) sowie die in §4.2 erklärte Intervallbedingung in einem mittleren Viertel. Die gemeinsame Wahrscheinlichkeit für irgendeinen der Endpunkte dieser Gruppe ist somit höchstens

$$
       C\left(1+\frac{a_*}{H_*}\right)^\gamma
              \frac{I_a}{(1+a_*)^{3/2}}\frac{J_k}{(1+b_*)^{3/2}} .   \tag{22}
$$

Bei $a_*\ge b_*$ fordern wir stattdessen (19), (20) und die Intervallbedingung am ersten Stapel bei festem zweiten, am zweiten Stapel (19) und (21). Das gibt

$$
         C\frac{(1+a_*/H_*)^\gamma}{(1+a_*)^{3/2}}
           \min\left(\frac1{\sqrt{1+b_*}},\frac{J_k}{1+b_*}\right).  \tag{23}
$$

Der rechte Kandidat wird gespiegelt. Die Gruppeneinteilung nach der Zeit des dann ersten Stapels ist erlaubt, da nur eine obere Schranke der Wahrscheinlichkeit für irgendeinen Kandidaten gebraucht wird.

Die Größen $a_*,b_*$ in den Summen über Gruppen haben bis auf Randgruppen Schrittweite eins mit einem Fehler höchstens $p$ je Lage, die beiden Werte $H_*,H$ sind vergleichbar. Die Summation von (22) und (23) entspricht daher genau der Rechnung in Linear (18), (19), diesmal mit reellen Längen. Mit der in §4 herausgenommenen Ausnahme ergibt sie für das volle Ereignis

$$
        P_l\le C\left[
        \left(\frac{M+1}{H}\right)^{2\gamma}
                               \frac{J_k}{(1+k)^{3/2}}
       +\left(\frac{M+1}{H}\right)^\gamma
                               \frac{\sqrt{J_k}}{(1+k)^{5/4}}\right]+C_\eta e^{-c_\eta A}.
$$

Zur ersten Summe benutzt man $\sum_{a_*\le k} I_a/(1+a_*)^{3/2}\le C(1+u\log(1+k/H))$. In der zweiten nimmt man das geometrische Mittel der beiden Alternativen. Wie in HochWege §6 ergeben die Integrale ab $k\ge K$ aus den logarithmischen Anteilen höchstens $C(K+1)^{-1/4}\log^2(K+2)$ und aus den anderen höchstens $C(u+\sqrt u)$. Die Schichten folgen in Abstand $p$ in der skalierten Zeit. Der gesonderte Ausnahmeterm kostet in der mit $p$ multiplizierten Summe höchstens $C_\eta(1+M)e^{-c_\eta A}\le\sqrt u$, wie in §4. Das beweist (5).

### 6.1 Beliebige Anfangsgewichte

Seien auf der Schicht $R$ nichtnegative Gewichte mit Maximum und gesamter Variation einschließlich der äußeren Nullwerte höchstens $W$. Frühe Entscheidungen bis $R_1$ dürfen jetzt auch zwischen null und eins liegen. Dann gilt für jede folgende Schicht mit $i+j=l$ und $k=pl$

$$
 \sum_{i+j=l}\mathbb E\left[w_{ij}
            \left(1+\frac{|U_i|}{\sqrt{1+k}}\right)
                           e^{-c'|Z_{ij}|/\sqrt H}\right]
     \le \frac{C W}p
                 \min\left(1,\frac{\sqrt H}{\sqrt{1+k}}\right).      \tag{24}
$$

Wie immer werden links nur zulässige Punkte benutzt. Man kann $H$ durch eins ersetzen oder den Exponentialfaktor ganz fortlassen, letzteres mit dem Minimum eins. Dies folgt aus $w_{ij}\le W$ und (4), weil das positive Gewicht einen entsprechenden Weg erfordert. Die Summen sind die aus HochWege (16) mit voller Schrittweite auf dem Einzelgitter.

Eine nichtnegative Anfangsfolge ist die Summe oder das Integral von gewichteten Intervallen mit Gesamtkoeffizient höchstens $W$. Man zerlege dazu jede Superniveaumenge in ihre Intervallkomponenten. Das Integral ihrer Anzahl ist die Summe der positiven Zuwächse der Folge ab dem äußeren Nullwert. Bei nichtbinären Entscheidungen bis $R_1$ kann man nach Hilfssätze §2 an jedem Punkt ein unabhängiges Los mit dem entsprechenden Mittel ziehen. Diese Zerlegung darf für feste Stapel vorgenommen werden. Für die spätere Schicht wird dann

$$
   \sum_{i+j=l}|w_{i-1,j}-w_{i,j-1}|
                         \mathbf1_{\{|Z_{ij}|\le D_0\}}
$$

über zulässige Punkte durch $2W$ mal den Indikator des möglichen Kandidatenereignisses geschätzt. Jede einzelne Intervallfolge hat nämlich höchstens zwei Kandidaten. Der zulässige Bereich ist bei Rückverfolgung abgeschlossen. Man kann alle Entscheidungen außerhalb ergänzen und die Intervallrechnung auf dem vollständigen Gitter machen. Die nötigen Vorwärtswege und Rückwärtstests für einen zulässigen Kandidaten liegen in seinem eigenen Rechteck.

## 7. Frühzeitige Kandidaten in einem schmalen Bereich

Für eine weitere Rechnung brauchen wir in (5) zu Beginn eine kleinere Intervallbreite. Sei $pR_1\le D_1\rho$, $p\le\rho$ und $1/2\le |Z_{00}|\le 2$, mit festem $D_1$. Dann gilt für alle festen $D_2\ge1,K\ge1$

$$
  p\sum_{\substack{R_1<l\\pl<K}}
    \Pr\big(\text{möglicher zulässiger Kandidat bei }
                           |Z_{ij}|\le D_2\rho\text{ auf Schicht }l\big)
                 \le C(K+1)\rho .                                   \tag{25}
$$

Die Konstante ist unabhängig von $K$ und der weiteren Verkleinerung der kleinen Parameter. Dazu muss $u$ auch hinreichend klein für die folgenden Schrittgrenzen sein. An einem Misserfolg des ersten Arms sinkt $Z$ um einen Betrag zwischen $cp$ und $Cp$, am zweiten steigt es entsprechend. Ein Erfolg bewegt es in der umgekehrten Richtung um mindestens $c$. Das folgt aus den Posteriorschritten und (1).

Zum Beweis sei $Z_{00}>0$. Wir dürfen zunächst annehmen, dass beide Stapel bis zu $\lceil (D_1+2)\rho/p\rceil+2$ nur Misserfolge enthalten. Die Ausnahme kostet $C\rho$ in Wahrscheinlichkeit, direkt durch die Erwartungswerte der Erfolgszahlen. Betrachte auf dem nur vom ersten Stapel abhängigen Weg $(i,0)$ das erste Erreichen einer Lage höchstens $D_3\rho$ mit großem festem $D_3$. Wir stoppen vorher an der Zeitgrenze oder beim Überschreiten der Erfolgszahlschranke. Bis zum Erreichen dieser Lage ist auf jeder noch möglichen aktiven Fortsetzung nach der Ausnahmeschicht nur ein erster Zug möglich, solange der zweite Zähler die Anfangslänge nicht überschritten hat. Denn der getestete nächste zweite Zug ist ein Misserfolg und $Z$ liegt auch nach ihm über $C_1\rho$. Durch Induktion über die Schichten bleibt der zweite Zähler daher in diesem Anfangsbereich. Vor Erreichen des genannten ersten Zählers kann kein Kandidat mit der verlangten kleinen Lage vorkommen, wenn $D_3$ auch größer als $D_2$ gewählt wird. Die unvermeidliche Unsicherheit der ersten Schichten ist in der Anfangslänge enthalten.

Bei Erreichen der genannten Lage liegt sie zwischen $D_3\rho-Cp$ und $D_3\rho$. Alle zu diesem ersten Zähler gehörigen noch möglichen Punkte mit zweitem Zähler höchstens $R_1+1$ haben also $|Z|\le C\rho$. Fordere jetzt auf dem ersten Stapel nach diesem Erreichen und auf dem zweiten nach der Anfangslänge noch jeweils $\lceil D_4\rho/p\rceil+3$ Misserfolge, soweit die Stapel reichen. Die zusätzliche Ausnahme kostet höchstens $C\rho$, durch die bedingten Erfolgswahrscheinlichkeiten und die Stoppzeit auf dem ersten Stapel. Hier genügt es, die Wahrscheinlichkeit eines Erfolgs vor der verlangten Zahl von Misserfolgen abzuschätzen. Auf dem zweiten Stapel darf man diesen Abschnitt von vornherein zusammen mit dem Anfangsstück festlegen.

Eine Fortsetzung allein mit Misserfolgen kann nach dem ersten Schritt höchstens einmal den Arm wechseln. Nach dem Wechsel zum Arm mit größerer Masse bleibt dieser der größere. Solange nur ein Arm gezogen wird, ist wegen des Fortschritts um mindestens $cp$ und (2) die Länge eines solchen Blocks bei $|Z|\le C\rho$ am Blockanfang höchstens $C'\rho/p+1$. Auch am etwaigen Wechsel ist die Lage noch höchstens $C''\rho$ im Betrag. Daher genügt ein festes $D_4$, um alle möglichen Fortsetzungen bis zu ihrem Ende zu erfassen. Ein Kandidat kann höchstens noch einen Schritt später liegen. Die möglichen Schichtzahlen in diesem Bereich umfassen somit höchstens $C\rho/p+C$ Stellen. Auf den Ausnahmen ist die Gesamtzahl höchstens $K/p+1$. Damit folgt (25), bei negativem Start mit vertauschten Rollen. $\square$
