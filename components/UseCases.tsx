import { useCasesFor, type UseCaseCard, type UseCaseRun } from "@/lib/usecases";

function runs(parts: UseCaseRun[], key: string) {
  return parts.map((part, i) => {
    const k = `${key}-${i}`;
    if (typeof part === "string") return <span key={k}>{part}</span>;
    if ("sup" in part) return <sup key={k}>{part.sup}</sup>;
    if ("em" in part) return <em key={k}>{part.em}</em>;
    return (
      <a key={k} href={part.href} target="_blank" rel="noreferrer">
        {part.link}
      </a>
    );
  });
}

function Icon({ name }: { name: UseCaseCard["icon"] }) {
  if (name === "route" || name === "stops") {
    return (
      <svg className="ic" viewBox="0 0 48 48" aria-hidden="true">
        <circle cx="10" cy="36" r="3" />
        <circle cx="38" cy="12" r="3" />
        <path d="M13 34 C20 34 18 14 35 14" />
        <path d="M18 28 h8 M24 22 h8" />
      </svg>
    );
  }
  if (name === "key" || name === "factor") {
    return (
      <svg className="ic" viewBox="0 0 48 48" aria-hidden="true">
        <circle cx="16" cy="22" r="8" />
        <path d="M22 26 L40 40 M32 32 l6 2 M34 36 l5 2" />
      </svg>
    );
  }
  if (name === "zeros") {
    return (
      <svg className="ic" viewBox="0 0 48 48" aria-hidden="true">
        <path d="M6 40 H42 M24 40 V8" />
        <circle cx="24" cy="16" r="2" />
        <circle cx="24" cy="24" r="2" />
        <circle cx="24" cy="32" r="2" />
      </svg>
    );
  }
  if (name === "curve") {
    return (
      <svg className="ic" viewBox="0 0 48 48" aria-hidden="true">
        <path d="M6 36 C14 8 22 8 24 24 C26 40 34 40 42 12" />
      </svg>
    );
  }
  if (name === "atom") {
    return (
      <svg className="ic" viewBox="0 0 48 48" aria-hidden="true">
        <circle cx="24" cy="24" r="3" />
        <ellipse cx="24" cy="24" rx="16" ry="7" />
        <ellipse cx="24" cy="24" rx="16" ry="7" transform="rotate(60 24 24)" />
        <ellipse cx="24" cy="24" rx="16" ry="7" transform="rotate(120 24 24)" />
      </svg>
    );
  }
  if (name === "clock") {
    return (
      <svg className="ic" viewBox="0 0 48 48" aria-hidden="true">
        <circle cx="24" cy="24" r="16" />
        <path d="M24 14 V24 L32 28" />
      </svg>
    );
  }
  if (name === "flow") {
    return (
      <svg className="ic" viewBox="0 0 48 48" aria-hidden="true">
        <path d="M4 28 C14 18 30 16 44 26 C30 31 14 32 4 28 Z" />
        <path d="M4 12 C16 9 32 9 44 14" />
        <path d="M4 40 C16 41 32 41 44 38" />
      </svg>
    );
  }
  if (name === "cloud") {
    return (
      <svg className="ic" viewBox="0 0 48 48" aria-hidden="true">
        <path d="M13 32 a8 8 0 0 1 1-16 a10 10 0 0 1 19 3 a7 7 0 0 1-1 13 Z" />
        <path d="M16 38 l-2 5 M24 38 l-2 5 M32 38 l-2 5" />
      </svg>
    );
  }
  return (
    <svg className="ic" viewBox="0 0 48 48" aria-hidden="true">
      <circle cx="24" cy="24" r="19" />
      <circle cx="24" cy="24" r="3" />
      <g>
        <path d="M24 21 C22 12 27 6 33 8 C33 14 29 19 26 21 Z" />
      </g>
      <g transform="rotate(120 24 24)">
        <path d="M24 21 C22 12 27 6 33 8 C33 14 29 19 26 21 Z" />
      </g>
      <g transform="rotate(240 24 24)">
        <path d="M24 21 C22 12 27 6 33 8 C33 14 29 19 26 21 Z" />
      </g>
    </svg>
  );
}

/** "Use cases if solved", shown only when content/use-cases.json has an entry for this problem id. */
export default function UseCases({ id }: { id: string }) {
  const data = useCasesFor(id);
  if (!data) return null;
  return (
    <section className="usecases" id="usecases" aria-labelledby="usecases-title">
      <span className="tag">{data.badge}</span>
      <p className="kick" id="usecases-title">{data.overline}</p>
      <div className="hero">
        <div>
          <p className="big">
            {data.hero.figure}
            {data.hero.unit ? <small>{data.hero.unit}</small> : null}
          </p>
          <p className="bigcap">{runs(data.hero.caption, "cap")}</p>
        </div>
        <div className="hook">
          <h3>{data.hero.headline}</h3>
          <p>{data.hero.sentence}</p>
        </div>
      </div>
      <div className="cards">
        {data.cards.map((card) => (
          <article className="card" key={card.title}>
            <Icon name={card.icon} />
            <p className="fig">{card.figure}</p>
            <h4>{card.title}</h4>
            <p className="sent">{card.sentence}</p>
            <p className="src">
              <a href={card.sourceHref} target="_blank" rel="noreferrer">{card.sourceLabel}</a>
            </p>
          </article>
        ))}
      </div>
      <details className="more">
        <summary>{data.detailsSummary}</summary>
        <div className="mbody">
          {data.blocks.map((block) => (
            <div key={block.title} className={block.wide ? "wide" : undefined}>
              <h5>{block.title}</h5>
              <ul className={block.sources ? "srcs" : undefined}>
                {block.items.map((item, i) => (
                  <li key={i}>{runs(item, block.title)}</li>
                ))}
              </ul>
            </div>
          ))}
        </div>
      </details>
    </section>
  );
}

export function hasUseCases(id: string): boolean {
  return useCasesFor(id) !== null;
}
